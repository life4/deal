"""Compare the cost of a call in two source trees of deal.

    python3 -m benchmarks.compare ../deal-before ../deal-after

The trees are measured in turns, each time in a new process,
so a load of the machine affects both of them. The time is the CPU time.
"""
import subprocess
import sys
from argparse import ArgumentParser
from pathlib import Path
from statistics import median
from typing import Dict, List


SETUPS = {
    'no contracts': '',
    'one pre and one post': """
        @deal.pre(lambda x: x > 0)
        @deal.post(lambda r: r < 100)
    """,
    'has': '@deal.has()',
}
# Runs in a child process. Prints the time of one call in picoseconds.
CHILD = """
import sys
from pathlib import Path
from time import process_time_ns
from timeit import Timer

import deal

root, number, decorators = sys.argv[1:]
assert Path(deal.__file__).resolve().parent.parent == Path(root), deal.__file__
calls = []
source = decorators + '\\ndef f(x):\\n  calls.append(x)\\n  return x\\n'
exec(source, globals())

# make sure that the contracts are checked, and warm up
for bad in (0, 100) if 'pre' in decorators else ():
    try:
        f(bad)
    except deal.ContractError:
        pass
    else:
        raise AssertionError('contract is not checked')

source = source.replace('calls.append(x)', 'pass')
exec(source, globals())
f(1)
number = int(number)
elapsed = Timer('f(1)', globals=globals(), timer=process_time_ns).timeit(number)
print(elapsed * 1000 // number)
"""


def measure(tree: Path, decorators: str, number: int) -> int:
    lines = [line.strip() for line in decorators.strip().splitlines()]
    cmd = [sys.executable, '-c', CHILD, str(tree), str(number), '\n'.join(lines)]
    # with `-c`, modules from the current directory go first
    result = subprocess.run(cmd, cwd=str(tree), stdout=subprocess.PIPE, check=True)
    return int(result.stdout)


def format_times(times: List[int]) -> str:
    low, mid, high = (int(t) // 1000 for t in (min(times), median(times), max(times)))
    return f'{mid} ns ({low}..{high})'


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument('before', type=Path)
    parser.add_argument('after', type=Path)
    parser.add_argument('--runs', type=int, default=15)
    parser.add_argument('--number', type=int, default=100_000)
    args = parser.parse_args()
    trees = [args.before.resolve(), args.after.resolve()]

    for name, decorators in SETUPS.items():
        times: Dict[int, List[int]] = {0: [], 1: []}
        for run in range(args.runs):
            # swap the order every time
            for index in ((0, 1) if run % 2 else (1, 0)):
                times[index].append(measure(trees[index], decorators, args.number))
        ratios = [after / before for before, after in zip(times[0], times[1])]
        print(name)
        print(f'  before: {format_times(times[0])}')
        print(f'  after:  {format_times(times[1])}')
        print(f'  after / before: {median(ratios):.2f} ({min(ratios):.2f}..{max(ratios):.2f})')


if __name__ == '__main__':
    main()
