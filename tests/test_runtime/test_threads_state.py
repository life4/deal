"""Contracts are checked whatever other threads and tasks do.

Every test holds the other thread at a known place,
so the result doesn't depend on how threads are scheduled.
"""
import asyncio
import inspect
from concurrent.futures import ThreadPoolExecutor

import pytest

import deal
from deal._state import state

from .helpers import TIMEOUT, paused, run_in_thread, run_sync


pytestmark = [
    pytest.mark.usefixtures('restore_state'),
    pytest.mark.filterwarnings('ignore:It is pytest but deal is disabled'),
]


@pytest.fixture
def restore_state():
    state.reset()
    yield
    state.removed = False
    state.reset()


@deal.pre(lambda x: x > 0)
def positive(x):
    return x


@deal.pre(lambda x: x > 0)
async def async_positive(x):
    return x


@deal.pre(lambda x: x > 0)
def iter_positive(x):
    yield x


def is_checked() -> bool:
    """Check if a broken contract raises in the current thread.
    """
    try:
        positive(-1)
    except deal.PreContractError:
        return True
    return False


# Calls that evaluate a condition which calls `pause`.

def pause_in_pre(pause):
    deal.pre(lambda: pause())(lambda: None)()


def pause_in_post(pause):
    deal.post(lambda r: pause())(lambda: None)()


def pause_in_ensure(pause):
    deal.ensure(lambda result: pause())(lambda: None)()


def pause_in_async_pre(pause):
    @deal.pre(lambda: pause())
    async def func():
        pass
    run_sync(func())


def pause_in_async_post(pause):
    @deal.post(lambda r: pause())
    async def func():
        pass
    run_sync(func())


def pause_in_iter_pre(pause):
    @deal.pre(lambda: pause())
    def func():
        yield
    list(func())


def pause_in_iter_post(pause):
    @deal.post(lambda r: pause())
    def func():
        yield
    list(func())


@pytest.mark.parametrize('call', [
    pause_in_pre,
    pause_in_post,
    pause_in_ensure,
    pause_in_async_pre,
    pause_in_async_post,
    pause_in_iter_pre,
    pause_in_iter_post,
])
def test_condition_in_other_thread(call):
    with paused(call):
        with pytest.raises(deal.PreContractError):
            positive(-1)


def break_post():
    deal.post(lambda r: r > 0)(lambda: -1)()


def break_ensure():
    deal.ensure(lambda x, result: result > x)(lambda x: x)(1)


def break_raises():
    @deal.raises(KeyError)
    def func():
        raise ValueError
    func()


def break_reason():
    @deal.reason(ValueError, lambda: False)
    def func():
        raise ValueError
    func()


def break_has():
    deal.has()(lambda: print('hi'))()


def break_async():
    run_sync(async_positive(-1))


def break_iter():
    next(iter_positive(-1))


def break_iter_post():
    @deal.post(lambda r: r > 0)
    def func():
        yield -1
    next(func())


@pytest.mark.parametrize('call, error', [
    (break_post, deal.PostContractError),
    (break_ensure, deal.PostContractError),
    (break_raises, deal.RaisesContractError),
    (break_reason, deal.ReasonContractError),
    (break_has, deal.SilentContractError),
    (break_async, deal.PreContractError),
    (break_iter, deal.PreContractError),
    (break_iter_post, deal.PostContractError),
])
def test_condition_in_other_thread__all_contracts(call, error):
    with pytest.raises(error):
        call()
    with paused(pause_in_pre):
        with pytest.raises(error):
            call()


def test_condition_in_other_thread__started_generator():
    @deal.post(lambda r: r > 0)
    def func():
        yield 1
        yield -1

    generator = func()
    assert next(generator) == 1
    with paused(pause_in_pre):
        with pytest.raises(deal.PostContractError):
            run_in_thread(next, generator)


def test_condition_in_other_thread__thread_pool():
    def job(x):
        with pytest.raises(deal.PreContractError):
            positive(-x)
        return positive(x)

    with paused(pause_in_pre), ThreadPoolExecutor(max_workers=2) as pool:
        assert list(pool.map(job, range(1, 9), timeout=TIMEOUT)) == list(range(1, 9))


def test_condition_in_other_thread__tasks():
    async def main():
        tasks = [asyncio.ensure_future(async_positive(x)) for x in (-1, 1)]
        return await asyncio.gather(*tasks, return_exceptions=True)

    with paused(pause_in_pre):
        bad, good = run_sync(main())
    assert isinstance(bad, deal.PreContractError)
    assert good == 1


# Conditions don't check contracts inside of themselves.

@pytest.mark.parametrize('call', [
    lambda: positive(-1),
    lambda: run_sync(async_positive(-1)),
    lambda: next(iter_positive(-1)),
])
def test_no_contracts_in_condition(call):
    # The valid call goes first: when it's done, contracts must stay off.
    pre = deal.pre(lambda: positive(1) == 1 and call() == -1)(lambda: 13)
    post = deal.post(lambda r: positive(1) == 1 and call() == -1)(lambda: 13)
    assert pre() == 13
    assert post() == 13
    with pytest.raises(deal.PreContractError):
        call()


def test_contracts_after_error_in_condition():
    func = deal.pre(lambda: 1 / 0)(lambda: None)
    with pytest.raises(ZeroDivisionError):
        func()
    assert is_checked()


def test_dispatch_in_condition():
    @deal.dispatch
    def double(x):
        raise NotImplementedError

    double.register(deal.pre(lambda x: x == 3)(lambda x: 6))
    double.register(deal.pre(lambda x: x == 4)(lambda x: 8))

    func = deal.pre(lambda: double(4) == 8 and positive(-1) == -1)(lambda: 13)
    assert func() == 13
    assert is_checked()


def _enable(other):
    deal.enable()
    return other.finish()


def _reset(other):
    deal.reset()
    return other.finish()


def _dispatch(other):
    func = deal.dispatch(lambda: None)
    func.register(lambda: other.finish())
    return func()


@pytest.mark.parametrize('finish', [_enable, _reset, _dispatch])
def test_no_contracts_in_condition__enabled_by_other_thread(finish):
    def call(pause):
        return deal.pre(lambda: pause() and positive(-1) == -1)(lambda: 13)()

    with paused(call) as other:
        assert finish(other) == 13


# Threads and tasks started by a function or by a condition.

def test_thread_started_in_function():
    @deal.pre(lambda: True)
    def func():
        return run_in_thread(is_checked)

    assert func() is True


def test_thread_started_in_condition():
    func = deal.pre(lambda: run_in_thread(is_checked))(lambda: 13)
    assert func() == 13


def test_task_started_in_function():
    @deal.pre(lambda: True)
    async def func():
        return await asyncio.ensure_future(async_positive(-1))

    with pytest.raises(deal.PreContractError):
        run_sync(func())


def test_task_started_in_condition():
    # The task starts when the condition is already checked.
    async def main():
        tasks = []

        def condition():
            tasks.append(asyncio.ensure_future(async_positive(-1)))
            return True

        deal.pre(lambda: condition())(lambda: None)()
        await tasks[0]

    with pytest.raises(deal.PreContractError):
        run_sync(main())


# The switch is for the whole process.

def _disable():
    deal.disable()


def _disable_permament():
    deal.disable(permament=True)


@pytest.mark.parametrize('disable', [_disable, _disable_permament])
def test_disable_acts_on_running_thread(disable):
    def call(pause):
        before = is_checked()
        pause()
        return before, is_checked()

    with paused(call) as other:
        disable()
        assert other.finish() == (True, False)


@pytest.mark.parametrize('enable', [deal.enable, deal.reset])
def test_enable_acts_on_running_thread(enable):
    def call(pause):
        before = is_checked()
        pause()
        return before, is_checked()

    deal.disable()
    with paused(call) as other:
        enable()
        assert other.finish() == (False, True)


def test_switch_from_other_thread():
    run_in_thread(deal.disable)
    assert not is_checked()
    run_in_thread(deal.enable)
    assert is_checked()
    run_in_thread(deal.disable)
    assert not is_checked()
    run_in_thread(deal.reset)
    assert is_checked()
    run_in_thread(_disable_permament)
    assert not is_checked()
    with pytest.raises(RuntimeError):
        deal.enable()


def test_switch_from_other_task():
    async def main():
        async def switch():
            deal.disable()

        assert is_checked()
        await asyncio.ensure_future(switch())
        return is_checked()

    assert run_sync(main()) is False


@pytest.mark.parametrize('disable', [_disable, _disable_permament])
@pytest.mark.parametrize('call', [
    pause_in_pre,
    pause_in_post,
    pause_in_async_pre,
    pause_in_async_post,
    pause_in_iter_pre,
    pause_in_iter_post,
])
def test_disable_is_kept_after_condition_in_other_thread(call, disable):
    with paused(call) as other:
        disable()
        other.finish()
        assert not is_checked()


# `deal.dispatch` turns contracts on only for its own call.

def dispatch_and_pause(pause):
    func = deal.dispatch(lambda: None)

    @func.register
    def _():
        pause()
        return is_checked()

    return func()


def test_dispatch_in_other_thread__disabled():
    deal.disable()
    with paused(dispatch_and_pause) as other:
        assert not is_checked()
        assert other.finish() is True


def test_dispatch_in_other_thread__disable_is_kept():
    with paused(dispatch_and_pause) as other:
        deal.disable()
        other.finish()
        assert not is_checked()


def test_dispatch_overlap__enabled_until_the_end_of_the_call():
    deal.disable()
    with paused(dispatch_and_pause) as first, paused(dispatch_and_pause) as second:
        assert first.finish() is True
        assert second.finish() is True


def test_dispatch_overlap__disable_is_kept():
    deal.disable()
    with paused(dispatch_and_pause) as first, paused(dispatch_and_pause) as second:
        first.finish()
        second.finish()
        assert not is_checked()


# Calls that wrap `condition` into each place where deal evaluates a condition.

def check_async_pre(condition):
    @deal.pre(lambda: condition())
    async def func():
        return 13
    return run_sync(func())


def check_async_post(condition):
    @deal.post(lambda r: condition())
    async def func():
        return 13
    return run_sync(func())


def check_iter_pre(condition):
    @deal.pre(lambda: condition())
    def func():
        yield 13
    return next(func())


def check_iter_post(condition):
    @deal.post(lambda r: condition())
    def func():
        yield 13
    return next(func())


@pytest.mark.parametrize('check', [
    check_async_pre,
    check_async_post,
    check_iter_pre,
    check_iter_post,
])
def test_no_contracts_in_condition__async_and_generators(check):
    assert check(lambda: positive(-1) == -1) == 13
    assert is_checked()


@pytest.mark.parametrize('call', [
    lambda: positive(1),
    lambda: run_sync(async_positive(1)),
    lambda: list(iter_positive(1)),
])
def test_dispatch__contracts_are_on_until_the_end(call):
    # A contract checked by the function must not turn off the next ones.
    func = deal.dispatch(lambda: None)

    @func.register
    @deal.pre(lambda: True)
    def _():
        before = is_checked()
        call()
        return before, is_checked()

    deal.disable()
    assert func() == (True, True)
    assert not is_checked()


def test_switch_acts_at_once():
    func = deal.dispatch(lambda: None)

    @func.register
    def _():
        deal.disable()
        return is_checked()

    assert func() is False
    assert not is_checked()

    deal.enable()
    results = []

    def condition():
        for switch in (deal.enable, deal.disable, deal.reset):
            switch()
            results.append(is_checked())
        return True

    deal.pre(lambda: condition())(lambda: None)()
    assert results == [True, False, True]


class Suspend:
    def __await__(self):
        yield


def test_generator_advanced_by_other_thread():
    # The condition is evaluated in another thread than on the previous step.
    holder = [lambda: True]

    @deal.post(lambda r: holder.pop()() and positive(-1) == -1)
    def func():
        yield 1
        yield 2

    generator = func()
    assert next(generator) == 1

    def call(pause):
        holder.append(pause)
        assert next(generator) == 2
        return is_checked()

    with paused(call) as other:
        assert is_checked()
        assert other.finish() is True


def test_coroutine_advanced_by_other_thread():
    holder = []

    @deal.post(lambda r: holder[0]() and positive(-1) == -1)
    async def func():
        await Suspend()

    coroutine = func()
    coroutine.send(None)

    def call(pause):
        holder.append(pause)
        with pytest.raises(StopIteration):
            coroutine.send(None)
        return is_checked()

    with paused(call) as other:
        assert is_checked()
        assert other.finish() is True


def test_first_call_in_two_threads():
    # deal gets the signature on the first call. Hold the first thread there.
    class Function:
        def __call__(self, x):
            return x

        @property
        def __signature__(self):
            if holder:
                holder.pop()()
            return inspect.signature(lambda x: x)

    holder = []
    func = deal.pre(lambda _: _.x > 0)(Function())

    def call(pause):
        holder.append(pause)
        return func(1)

    with paused(call) as other:
        assert func(2) == 2
        with pytest.raises(deal.PreContractError):
            func(-1)
        assert other.finish() == 1
