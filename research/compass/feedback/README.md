# A delayed bit chooses the next counter

An old count and a switch meet at an XOR. Its output starts another
[Compass counter](../overview/README.md) at zero or one. From then on any list
of counter commands can run. One initial program serves every allowed
old count. The left background has period 101 and the right is blank.

    python3 -m research compass_feedback 00101 --count 3
    python3 -m research compass_feedback 00101 --count 4
    python3 -m research compass_feedback 00101 --count 4 --flip

Both ordinary runs begin with the switch set to one. At tick 670, sites
669 through 671 read 100 on the first run and 101 on the second. One
tick later, the middle site gives one or zero. The next commands are
the same in both runs.

| Tick | Base | Count after input 3 | Count after input 4 |
| ---: | ---: | ---: | ---: |
| 1,509 | 521 | 1 | 0 |
| 2,329 | 401 | 2 | 0 |
| 3,149 | 281 | 3 | 0 |
| 3,969 | 161 | 0 | 1 |
| 4,789 | 41 | 0 | 2 |
| 5,609 | −79 | 1 | 0 |

The third run changes just the output at tick 671 on a diagnostic
copy. The count then follows the first column. Lean proves that
setting this one site to either value suffices to obtain that value
as the next count, regardless of the suffix to the right of the site.

## Where to look

Choose any nonnegative q, count c ≥ 9q+3 and switch D. Set
L = 2020q+670 and H = D XOR [c > 9q+3].

* At tick L, sites L−1, L, L+1 read D, 0, [c > 9q+3].
  At tick L+1 site L reads H.
* At tick L+31, the twelve sites starting at L−19 hold 3526 for
  H = 0 and 3671 for H = 1, least significant bit first.
* For n ≥ 0, the next counter is at base L−149−120n on tick
  L+839+820n. Initially it holds H. At base+3 read its zero flag.
  The complement of the bit at base−1 is the next command. The
  updated zero flag is at base−117 after another 820 ticks.

The new counter travels left when zero. Otherwise its marker
travels right. A zero command preserves zero and increments
a positive count. A one command takes zero to one and resets
a positive count to zero.

## Why the output controls a later write

The original counter marker, stock in front of that marker and raw
switch at site −1 are unchanged. The cells at sites −2 and earlier
prepare the receiver. The two histories at rays −1 and 0, in a
frame moving right one site per tick, agree for all allowed counts
until the output. The receiver therefore needs no information about c.

After the XOR, a [raw receiver](../../../Rule30/RawSensor.lean) and
[branch](../../../Rule30/ForkSelector.lean) use thirty ticks to expose one of
two words. The next eight sites on their left together contain 240.
Both options share one translated period-101 stock farther left.
After 29 ticks on one path and 28 on the other, there is a moving
counter signal. Another 779 or 780 ticks give the two legal positions
at a common time. Both paths expose the same left boundary histories,
so exactly the same preparation supplies every future command.

This construction uses the delayed gate as a transfer instruction.
The earlier sites carrying the receiver replace the original
counter program there. The proof of [simultaneous reset and late
read](../overview/README.md) applies to the original preparation. Here the
proof gives a late read and all subsequent commands. It does not
establish both the original simultaneous reset and this transfer
on one orbit. The transfer retains one comparison bit of the old
count. It leaves open the problem of a general decrement.

## Proofs and replay

The relevant namespace is `Rule30.Rotor.Front.Pair.Compass.Port`.
Import [CompassExterior](../../../Rule30/CompassExterior.lean) for the counter
results and [CompassLoop](../../../Rule30/CompassLoop.lean) for the alternate
receiver.

* [CompassWindow](../../../Rule30/CompassWindow.lean) proves the common
  histories. [CompassPort](../../../Rule30/CompassPort.lean) prepares the
  desired left tape and proves the physical XOR.
* [CompassDock](../../../Rule30/CompassDock.lean) checks the two routes.
  [CompassAlign](../../../Rule30/CompassAlign.lean) gives the common timing
  and unrestricted continuation. [CompassRestart](../../../Rule30/CompassRestart.lean)
  gives `boot` for a single arbitrary raw bit.
* [CompassFeedback](../../../Rule30/CompassFeedback.lean) proves `controlled`
  for the output and its next write, `route` and `trace` at all
  future command boundaries, and `resetTest` for the diagnostic copy.
* [CompassExterior](../../../Rule30/CompassExterior.lean) proves `sameControl`,
  `left`, `right` and `locate`. Translating all listed sites 44 places
  to the right puts every finite program on the exact same left
  phase as the original counter. The right tail stays blank.
* A second choice of receiver feeds the same bit to a repeating
  list of NAND gates, with the bit able to travel either way.
  [CompassTransfer](../../../Rule30/CompassTransfer.lean) proves the handoff.
  [CompassLoop](../../../Rule30/CompassLoop.lean) proves the ongoing orbit
  and eventual periodicity of the left. Its period may depend on
  the gate list and threshold.
* [Python replay](compass_feedback.py) and
  [JavaScript preparation](../../../docs/compass_feedback.mjs) use the
  unshifted coordinates above. [Tests](../../../tests/python/compass/test_compass_feedback.py)
  cover both switch values, both comparison results, two thresholds
  and the single-site diagnostic.
