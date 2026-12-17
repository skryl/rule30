# A recurring controlled write to a free target

The [seventh carry positions](../reach/README.md) are now certified
in Lean. The two loads B = 1 and B = 3 put the seventh carry at rays
170 and 177 respectively. Their only differing input cell is 184.

The [separation theorem](../../../Rule30/DoubleTapeSeparation.lean) proves
the values at 177 throughout both runs. In particular, at every
starting tick t, ray 177 holds on the first orbit and toggles on
the second over the next 1,034,240 ticks.

## Replace the lower data freely

[Theorem `Driver.write`](../../../Rule30/DoubleTapeControl.lean) works with
**any bit on ray 177 and any lower half-row**. Preserve the given
upper cells from ray 178 upwards. The loaded high bit V of B is on
ray 184. One epoch takes 64 operations. Each epoch has the following
physical interface, with j denoting the moving ray at site `t+j`.

| Offset | V low | V high |
|-------:|-------|--------|
| 0 | A = 3, B = 1 | A = 3, B = 3 |
| 16,160 | A = 0, B = 0 | A = 0, B = 2 |
| 16,184 | Ray 182 high | Ray 182 low |
| 1,034,240 | Ray 177 holds | Ray 177 toggles |

The entire upper region from 178 upwards returns. The same instruction
therefore repeats indefinitely. Its write is exactly the old target
XOR the negation of the observed B-zero pulse. Both possible initial
target bits obey that relation. The proof uses the rightmost difference
to remove the original target assumption by left permutivity.

`Driver.select` also permits toggling just 184 at any epoch boundary,
changing the future operation while preserving both the target and
all other cells. This switch is an external intervention. The
unmodified runs already have repeated autonomous writes. The identity
between the pulse and the write enable does not by itself prove an
exclusive physical path through the pulse cell.

## Verification

[`DoubleTapeReachTable`](../../../Rule30/DoubleTapeReachTable.lean) checks
the two 31-bit moving strips over 64 operations each. The intermediate
words split kernel reduction into pairs of operations. The physical
initial row uses no intermediate words. Serial elaboration keeps the
live memory of the checks bounded.

```sh
lake build Rule30.DoubleTapeControl
python3 -B -m unittest discover -s tests -p 'test_double_tape*.py' -v
python3 -B -m research double_tape_control 0 1 --epochs 3
python3 -B -m research double_tape_control 0 1 --epochs 3 --switch 1
```

The replay obtains the zero test directly from the physical sample
at 16,184. It checks the update and restoration of the full observed
upper strip. The optional switch flips one cell at the selected
boundary. The A and B registers remain modulo four. Autonomous
feedback from the free lower target into the upper control, and two
independently programmable unbounded magnitudes, remain open.
