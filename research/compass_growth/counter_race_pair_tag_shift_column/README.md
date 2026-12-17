# One stationary bit carries the clock, head and empty signal

Observe **only site 8**, once per raw tick. Stop at the first
**four consecutive ones**. This reports exactly the ordinary
empty command for the terminating branch of the
[shift table](../counter_race_pair_tag_shift/README.md).
On every continuing branch this word is absent forever.

Eleven successive samples of this very same bit also distinguish
first commands, second commands and idle ticks. The head is the
complement of the fifth sample in the register. Neither the
command receiver nor the alarm has a time or input argument.
All three-bit words occur on *every* continuing marked input,
so the four-bit alarm is shortest among fixed sliding tests at
this site.

## Receiver

Start empty. Append the raw site-8 bit on each tick and retain
at most eleven bits. The first four consecutive ones always
mean empty. For other outputs wait until the register is full.
Read patterns from oldest to newest, with ? matching either bit.

| First command | Second command |
|---|---|
| 10100011000 | 01000110000 |
| 10100100100 | 0100100100? |
| 10111000100 | 0111000100? |
| 000010???00 | 00010???000 |

All other full registers before the alarm mean idle. For either
kind of command read the complement of the fifth bit. The report
thus follows the physical head read by six ticks. The site,
polarity and register rules stay fixed on the ordinary runs
and across the diagnostic changes below.

## One ordinary computation, two outcomes

Use the cyclic tag table **(10, 10, ε, 10)**, with the usual
pop, conditional append and phase advance. Start with 2b copies
of 10 where b = 13(n+1)−2. Optionally insert one zero after
2c pairs for c = 13(k+1)−2 with 0 ≤ k ≤ n. Install the same
two independent fields and fixed periodic exteriors as in
[the spatial version](../counter_race_pair_tag_shift/README.md),
preparing for **93** updates. After four more raw ticks the
row is exactly its original 97-update board. The first four
samples are therefore physical prehistory of the first head.
The receiver starts at tick zero without any preloaded bits.

For command i the head tick is 4+11⌊i/2⌋+(i mod 2). Its report
ends at tick 10+11⌊i/2⌋+(i mod 2). These dates are consequences
of the orbit and the fixed register tests. The receiver does
not count ticks or advance a queue.

| Input | Nonempty commands | First empty report |
|---|---|---|
| Unmarked | 8b, half on generated items | 44b+10 |
| Extra zero | Infinitely many | Never |

The first alarm on the unmarked input occupies ticks 44b+7
through 44b+10. The Lean theorem `onset` gives its **start**.
The Python replay reports its **end**. Windows in `finite_trace`
and `live_trace` are indexed by their first tick. Their results
include every intervening idle position.

## Why the receiver works

On a terminating run the unprepared column has period eleven
up through two ticks beyond the nominal empty head read. The
moving packet then forces four ones. The proof checks all
windows near that arrival separately.

The continuing run enters a closed family of nine-cell
neighborhoods. After the transition each eleven-tick period
at site 8 takes the form **???00000010**. The register rules
are valid even if those three unknown bits are freely chosen
on every period. The transition itself requires the actual
approach to the marker and the first three protected samples.
A separate finite check covers each window spanning this change.

At T = 22c+6 the unedited marked and unmarked rows differ
only at site 11. The marked column contains every possible
three-bit word among the nine triples starting at ticks T−9
through T−1. Thus even a test accepting an arbitrary subset
of the eight triples must reject all of them to stay silent.
This bound concerns sliding tests without additional memory
at site 8. It does not constrain other locations or observers
with extra state.

## Causal changes outside and inside the observed column

On a separate copy of the marked run, lower only site 11 at T.
The change leaves every receiver sample through T intact.
It restores the unmarked future and first alarm at 44b+10.
Conversely raising that site on the unmarked run removes
the alarm forever. Every eleven-sample window crossing either
change still produces the correct command, including two
heads read before the change and reported afterwards. With
k = n the removed zero is the partner of the first generated
one, written on tick 4 and waiting for its next pop.

The same receiver also works on the diagnostic paths below.

* After any phase-0 write numbered j from zero, 0 ≤ j < 2b,
  raise site 11 at tick 22j+6. This inserts a zero, and the
  protected branch supplies all subsequent heads forever.
* At any second command 0 ≤ i < 4b, lower the two head copies
  at sites 8 and 10 at tick 11i+5. This admits a one ahead of
  the pending zero, even on the very last generated item.
  [The immediate detector](../counter_race_pair_tag_shift_scan_early/README.md)
  proves the complete queue at both sides of this pop.

For n = k = 0, T = 248. The marked command reports at 252
and 253 read zero and one. Lowering site 11 at 248 preserves
these reports, removes the zero generated at tick 4, and
restores the alarm at 494. The unedited marked run continues
with zero and one at 263 and 264 and never reports empty.

The stationary observer now uses one time column for all
decisions. Its input family still consists of compressed runs
of identical pairs with at most one initial marker. The
incoming packet distance encodes the original count. The
diagnostic changes are separate experiments. Arbitrary
appendants, independent payloads and repeated autonomous
admissions remain open.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftColumnMinimum
python3 -m research compass_growth_counter_race_pair_tag_shift_column 0
python3 -m research compass_growth_counter_race_pair_tag_shift_column 0 --marker 0
python3 -m research compass_growth_counter_race_pair_tag_shift_column 0 --marker 0 --remove
python3 -m research compass_growth_counter_race_pair_tag_shift_column 0 --insert 21
python3 -m research compass_growth_counter_race_pair_tag_shift_column 0 --admit 43
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_column.py'
```

The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagShiftColumnMinimum.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Shift.Column`.

| Theorems | Result |
|---|---|
| `head_at`, `ringing`, `dry_regular`, `permanent`, `Switches.clock` | Temporal receiver and clock |
| `installed`, `divided`, `same_size` | Fixed installation, split fields and common width |
| `finite_trace`, `live_trace`, `onset`, `forever`, `verdict` | All-tick output, exact timing and halting equivalence |
| `exchanged`, `zero_edit`, `one_edit` | Single-site handoff and two admission tests |
| `all_triples`, `minimal` | Sharp four-sample alarm bound |
