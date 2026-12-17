# What one generated command can change forever

[Log](../log/README.md) compares installed programs. Here the entire
initial row is the same throughout each experiment, including both
operands, the program, the initial backgrounds and every unused cell.

In a [Toggle](../toggle/README.md) program, each round computes a bit c.
At a known tick this bit is the high cell of the next instruction. In
the **ordinary** run Rule 30 uses c directly. In a **diagnostic** run
we may assign d to just that cell. No other changes are made. The
register returns NOT c and b XOR d. In particular the second operand
at the next round is a running parity.

## Two different ways the bit survives

* **Active register.** Use any sequence of gates that depend only on
  the first operand. Every generated command is then independent of
  the diagnostic writes. Flip just command j. At *every* later round k,
  the first operand is unchanged, while the second operand is inverted.
  The latter is a raw site 14 cells west of the register origin, 52 ticks
  after the round begins. This includes all visits
  `k = S + (3 + m)j + i` for positive S. The [affine theorem](../../../Rule30/MarchTapResult.lean)
  is sensitivity at the numerical visit indices of [Drum](../../penta/drum/README.md)
  on a different physical circuit. All these commands share one parity
  bit. There is no independent routing or Drum pin delivery here.
* **Eastern record.** Allow all two-input gates and all delays. Every
  sequence of k assigned bits can be recovered from k specified cells
  on the row after k rounds, given the common starting row and program.
  One can change the visible parity twice and restore it, yet leave the
  older commands distinguishable. The comparison is external.

## Where is the record?

For a round starting at tick T and site X with delay w, the header
is at tick T + 618 + 52w, site X − 279 − 26w. The next origin is at
T + 748 + 52w, X − 343 − 26w.

Two assignment histories first differing at this header are identical
immediately east of it. Left permutivity carries their rightmost
difference east at one site per tick. At the next round it is **194**
cells east of the new origin. Each subsequent round adds 1091 + 78w
to the offset, using that round's own w. Every later assignment is
west of the traveling difference and cannot change it.

Read those addresses oldest first. The first unequal command always
gives the first unequal sample. To recover the next command, compare
with a reference using the known prefix followed by zeroes. The
[comparison theorem](../../../Rule30/MarchTapCode.lean) also applies to the
ordinary orbit with its genuinely generated commands. It does not
give Rule 30 a way to run the reference comparisons. The additional
k independent input choices in this experiment are interventions.

## Checks

* [Frame](../../../Rule30/MarchTapFrame.lean) gives the physical locations
  and proves that assigning the natural headers recovers the original
  orbit. [Hold](../../../Rule30/MarchTapHold.lean) proves permanent separation.
* [Ready](../../../Rule30/MarchTapReady.lean) proves the register and western
  field invariant after any assignments. [Unary](../../../Rule30/MarchTapUnary.lean)
  proves that a single edited header changes only the second incoming
  operand among the pair, indefinitely.
* [Replay](march_tap.py) from 00 with repeated copies generates 010.
  At tick 2296 the register is 11 and the three archive sites read
  100. Flipping only headers 0 and 1 leaves the register at 11 but
  changes the archive to 010. The [tests](../../../tests/python/march/test_march_tap.py)
  check all eight three-command cases and delayed replays.

```sh
python3 -m unittest discover -s tests -p 'test_march_tap.py'
```
