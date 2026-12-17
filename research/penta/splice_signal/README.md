# Stationary detection and retry for a repeating Chime source

[Signal.compiled](../../../Rule30/PentaSpliceSignalCode.lean) gives a single
finite binary encoding for every [Chime](../splice_chime/README.md) cyclic
tag source. Start watching site 2 at tick zero. **Two consecutive zeros
occur exactly when the tag tape empties.** This pair ends at the first
missing high of the eleven-tick clock. Otherwise the clock continues
unchanged forever. No tracking, waits, control writes or interpreter
are needed during the run.

The physical circuit runs two passes over the source table. No separate
cutoff is supplied. A source has r mode-operand pairs, two possible live
register values and an absorbing empty tape. At each complete traversal
of the table, the source is either empty or back at phase zero with one
of those two register values. [Signal.bounded](../../../Rule30/PentaSpliceSignalBound.lean)
proves that two traversals suffice for exact eventual halting. The
installer uses the table size and local instructions. It never solves
for an intermediate value or the outcome.

This is a different installation from Chime's infinite moving observer.
It handles every source in that family, including all 16 tests. The
source has bounded memory. A stationary detector for an unbounded
growing queue is still open.

## Input and operation

The binary input is the initial register d, the test bits in order
00, 01, 10, 11, then r pairs of mode p and operand b. Begin the cyclic
tag tape with `d,!d`. For each pair of rules the first is active on
d = 1, the second on d = 0. The active rule computes c = b OR d.
A successful test on (p,c) gives an empty appendant. Otherwise write
the new register and its complement, taking c in high mode and !c in
low mode. The two consumed symbols and their successor state are
visible on the physical orbit.

Put D = 390r + 134 and A = 32D + 180 + ((54 − 71D − 180) mod 143).
Operation i starts at tick t = 195i and site a = A + 174r + 57 − 87i.
The following readings hold on each live pair. Low bits lie to the west.

| Tick | Site | Raw value |
|---:|---:|---|
| t | a−1 | Operand b |
| t | a+3 | Already empty flag, low on live pairs |
| t | a+7 | Register d, first source head |
| t+1 | a+6 | !d, second source head |
| t+13 | a−4 | Generated c, high bit of the next 19-cell instruction |
| t+65 | a−22 | A second copy of c |
| t+65 | a−20 | Already empty flag |
| t+195 | a−84 | Empty flag after both source steps |

The flag stays high after exhaustion. A final 130-tick map converts
the flag into a phase-3 or phase-4 packet for the fixed
[Splice Bell](../splice_bell/README.md) wall. Its four-tick adapter
delivers the bit at (D,A). The first 00, if present, ends at
D + 2A − 3. The program patch starts at site 13 and has length
between 12654r + 4520 and 12654r + 4662. Both backgrounds are fixed.
Changing only the initial register changes just site A + 174r + 64.

## A generated command with three possible outcomes

The first 19-cell word is 140453 + 262144b. Its output supplies
the last three bits of the next word, 0, 1, c. Only the earlier
16 bits are installed. For b = 0 these are 6569, followed by the
three commands 484843, 140453, 140453. For b = 1 they are 63785,
followed by three copies of 140453.

[Signal.accept](../../../Rule30/PentaSpliceSignalPulse.lean) proves delivery
for both choices of the generated bit, including when the actual cell
is overridden. Low and high live deliveries give packets 26 and 50
respectively. A third case, a tape that has already emptied, produces
packet 178. Its raw bit 7 distinguishes it from both live deliveries.
[Signal.action](../../../Rule30/PentaSpliceSignalAction.lean) applies the
[five-state map library](../../two/five_maps/README.md) for the next 130 ticks.
The two live registers use packets 50 and 178. An empty tape uses 26
or 238 according to the upcoming operand. Bit 3 distinguishes either
empty representation from both live ones.

## Causality and missed copies

For n ≥ 0, take n copies of `00 00 10` followed by `01 00 10`, with
initial register zero and test p AND c. The first n OR probes receive
low. The last pair of NORs generates a high register, so the next OR
probe succeeds. The source first empties at step 6(n+1).

[Retry.reset and retry](../../../Rule30/PentaSpliceSignalRetry.lean) examine
a separate experiment toggling just that successful command cell.
The next pair restarts the original source. Every admission until
the last one of the second pass is again low at the empty flag.
The final probe receives the repeated report, sets the flag and
triggers the same stationary alarm as the original run. For n = 1
the first empty step changes from 12 to 24 and the two-zero alarm
still ends at tick 161387. In the
[matched silent table](../../../Rule30/PentaSpliceSignalSilence.lean) replace
the lone 01 with 00. Now the wall is quiet forever. Toggling any one
of the generated OR reports makes the same wall fire.

An arbitrary flip can delay a decision beyond two traversals. For
example, `10 00` with initial zero and test p AND c reaches step 10
after toggling the second generated command, beyond the ordinary
eight-step allocation. [Fork.read](../../../Rule30/PentaSpliceSignalReserve.lean)
uses four traversals for diagnostics. Every flip at a live pair in
the first two passes then gets an exact eventual verdict. The modified
source resumes at the next phase of its original cyclic tag table,
with the appendant selected by the toggled cell. The proof includes
the actual pre-edit history of the stationary detector.

## Replay

```sh
make preload_fast orbit_fast
lake build Rule30.PentaSpliceSignalSilence
python -m research penta_splice_signal 00 00 10 01 00 10
python -m research penta_splice_signal 00 00 10 01 00 10 --edit 5
python -m research penta_splice_signal 10 00 --edit 1 --reserve
python -m unittest discover -s tests -p test_penta_splice_signal.py -v
```
