# A generated head after two writes

The same nine-cell [receiver](../pad/README.md) now reports a symbol
**written by the program**. Choose an even length L ≥ 2. The cyclic
tag rules are `(A, ε)`, with A a one followed by L − 1 zeros. The
two inputs are `101` and `1010`. They share an initial Rule 30 patch
except for a single cell. Both append A twice.

| Command index | Phase | Short input | Long input |
| --- | --- | --- | --- |
| 0 | 0 | 101 | 1010 |
| 1 | 1 | 01 A | 010 A |
| 2 | 0 | 1 A | 10 A |
| 3 | 1 | A A | 0 A A |
| 4 | 0 | rest of A, then A | A A |

On the short input the first symbol of A is the first phase-one
high, at command 3. Each subsequent high is also at phase one, so
the queue empties at command 3 + 2L. On the long input each high
arrives at phase zero. The machine regenerates A forever.

[TwiceResult](../../../Rule30/CopperTwiceResult.lean) proves that the word
`011011011` on sites 0 through 8 first appears at T + 72 on the
short input and never appears on the long input. A report is
equivalent both to a marked read and to eventual queue exhaustion.
The [simulation](../../../Rule30/CopperTwiceSim.lean) stops at the marked
read. The physical report can precede exhaustion.

## Time and address

In Binary strobes the short input reaches command 3 after
`E = 11 + 16 M (1 + M)`, with `M = 2^L`. For stride P the physical
contact time is `T = P E`. Two [families](../../../Rule30/CopperTwiceTime.lean)
give arbitrarily late contacts.

* For the fixed rules `(10, ε)`, E = 331. Use
  `P = 2556931685622890946980274627380289 + 13 · 2^112 k`
  for k ≥ 0.
* For every even L ≥ 108, use P = 1. The long delays now come
  from the writes themselves.

The [clock](../../../Rule30/CopperTwiceClock.lean) has the literal header A.
The Binary reader takes the program lengths and uses the initial
word and row for calibration. Both inputs have the same rank-four
tap, at site 31 at T. The [generated one](../../../Rule30/CopperTwiceContact.lean)
has a low there. The [other input](../../../Rule30/CopperTwiceMiss.lean)
has a high and an unmarked raw parse at T. Its genuine fourth
command comes **later**, at 651 strobes for L = 2. The table compares
command indices, not simultaneous physical rows.

## Physical mechanism

The [encoding](../../../Rule30/CopperTwiceEncode.lean) uses a fixed period-533
western background and blank east. The program and stride determine
the inverse preparation of the quiet target. Site `31 − T` is high
for the short input and low for the long input. All other initial
cells coincide. A [moving strip](../../../Rule30/CopperTwiceStart.lean) returns
after T − 11 ticks, a multiple of 2^112. At that time the two strips
differ only at site 20. After eleven further ordinary ticks several
cells differ, including the tap.

The [early exclusion](../../../Rule30/CopperTwicePast.lean) covers every
earlier tick. The [receiver](../../../Rule30/CopperTwiceAlarm.lean) uses the
permanent quiet lock on one branch and checks the positive nine-cell
word directly on the other. In a separate diagnostic copy, changing
only site 31 back to high at T defeats every marked parse and
suppresses the report through T + 72. Neither normal run has any
interventions.

The preparation reserves a known opportunity at the fourth command.
Input length alone predicts the answer on this pair. The construction
still needs a way to signal a first marked read at an unknown index.

## Verification

```sh
lake build Rule30.CopperTwiceResult
make orbit_fast
python3 -m research copper_twice
python3 -m unittest tests.python.copper.test_copper_twice
```

The Python and native replays check finite cones from T − 11 and
T − 38 through T + 72, with and without the separate veto. The
long return and all-time silence are proved in Lean.
