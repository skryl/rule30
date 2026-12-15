# Read every test from one stationary cell

Pick **one** column. Sample it once per tick starting at tick zero.
There are two choices on [Islands](QUICK_ISLANDS.md).

| Site | Time order, oldest first | Meaning | Last tick in slot k |
| --- | --- | --- | --- |
| 1 | `111000` | An enabled test missed | 240k + 78 |
| 1 | `111001` | An enabled test hit | 240k + 78 |
| 2 | `10100` | A hit | 240k + 77 |

The last column is for checking the observations. The reader never
needs the slot count, phase, tape or time. A disabled test sends
neither six-bit word. Consecutive windows are allowed to overlap.
At site 1, the first five bits `11100` alone tell you a test is
underway. The next physical bit gives its answer.

```python
last_five = 0
for bit in site_one:
    if last_five == 0b11100:
        print("hit" if bit else "miss")
    last_five = ((last_five << 1) | bit) & 31
```

## Try a real generated mark

On input `11001100`, each of two writers appends `1000`. The first
generated one lands on a marked phase. The second does not. Change
the freshly written state once, at site 7 on tick 2460, on a separate
copy. The roles reverse.

| Observation | Ordinary | One edit |
| --- | --- | --- |
| Site 1, ticks 2713–2718 | `111001` | `111000` |
| Site 1, ticks 3673–3678 | `111000` | `111001` |
| Site 2 completes `10100` | 2717 | 3677 |
| Sites 1–5 equal `00001` | 2717 | 3677 |

The [AVX replay](quick_islands_signal.py) checks the whole trace
through tick 6720. Only samples 2718 and 3678 change at site 1.
The raw readers operate independently. A separate check compares
them with the spatial detector and literal tag execution.

```sh
make orbit_fast
python3 quick_islands_signal.py 11001100
python3 quick_islands_signal.py 11001100 --flip 10 --written
python3 -m unittest discover -s tests -p 'test_quick_islands*.py'
lake build Rule30.QuickIslandsSignalResult
```

## Why the words are safe

[Primitive traces](Rule30/QuickIslandsSignal.lean) follow from
the existing register invariant. At every tick both choices at
site 17 are allowed. All compatible register words agree at sites
1 and 2. Rest, switch and bridge give identical traces for either
register value. Only the emit instruction distinguishes them.

[Signal.within](Rule30/QuickIslandsSignalWords.lean) checks every
starting offset of every instruction with either incoming register
value. The first five bits at each site are independent of the next
instruction, so the check covers all windows crossing a boundary.
Changing the entering state affects site 1 only at offset 78 of an
enabled test.

[Signal.frames, reports and physical_all](Rule30/QuickIslandsSignalResult.lean)
prove the exact dictionary on an ordinary orbit for any plan, even
an infinite one. Signal.all_marks and correct apply it to both tag
layouts and all tapes of the four-rule system. The proof covers
all ticks after the last input slot as well.

The stationary cell emits its own test flag and answer. The input
encoder still supplies the opportunities. A universal construction
would need new opportunities driven by the evolving tag queue.
