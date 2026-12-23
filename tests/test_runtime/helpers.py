from __future__ import annotations

import asyncio
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from threading import Event
from typing import Any, Callable, Iterator


# How long to wait for another thread before the test fails instead of hanging.
TIMEOUT = 30


def run_sync(coroutine):
    return asyncio.run(coroutine)


def run_in_thread(func: Callable, *args) -> Any:
    """Run the function in a new thread and return (or raise) what it does.
    """
    with ThreadPoolExecutor(max_workers=1) as pool:
        return pool.submit(func, *args).result(TIMEOUT)


class PausedCall:
    """A call that runs in another thread and stops where it calls `pause`.
    """

    def __init__(self, func: Callable) -> None:
        self._reached = Event()
        self._resumed = Event()
        self._pool = ThreadPoolExecutor(max_workers=1)
        self._future = self._pool.submit(func, self._pause)
        # don't wait for the pause if the call has failed before it
        self._future.add_done_callback(lambda _: self._reached.set())

    def _pause(self) -> bool:
        self._reached.set()
        assert self._resumed.wait(TIMEOUT)
        return True

    def wait_for_pause(self) -> None:
        assert self._reached.wait(TIMEOUT)
        if self._future.done():
            self._future.result()
            raise AssertionError('the call finished without a pause')

    def finish(self) -> Any:
        """Let the call go on and return (or raise) what it does.
        """
        self._resumed.set()
        return self._future.result(TIMEOUT)

    def close(self) -> None:
        self._resumed.set()
        self._pool.shutdown()


@contextmanager
def paused(func: Callable[[Callable[[], bool]], Any]) -> Iterator[PausedCall]:
    """Call `func(pause)` in another thread and hold it where it calls `pause()`.
    """
    call = PausedCall(func)
    try:
        call.wait_for_pause()
        yield call
    finally:
        call.close()
