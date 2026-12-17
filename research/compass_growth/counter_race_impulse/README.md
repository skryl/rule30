# A first zero test launches the later quotient tests

The [Grid program](../counter_race_grid/README.md) now runs with
two independent physical input fields, split at the fixed site zero.
Its first terminal Y test restores the background on the eastern side
except for one high cell. That same cell starts the westbound wave.
Every subsequent quotient endpoint depends on it, including the
decisive test after an unbounded number of divisions.

Changing just the high cell at that first test has three effects.

- The next write changes from zero to one.
- The reader advances to D1 instead of turning back at BACK.
- Every subsequent endpoint sampled on the original path becomes zero
  at its original laboratory site and time. The fixed detector stays
  silent forever, including on inputs that originally halted.

The alteration is a causal diagnostic. The changed reader takes a
different path. Only the unedited path is claimed to simulate the
ordinary source. The fixed detector still compares two arrival times
prepared from the independent inputs. It receives the wave from the
first test, with no feedback from the later decisions.

## Independent fields

Split a binary word into halves, giving the extra bit to the left.
Let n be the first half's length, i and j the two numbers of ones.
As in Grid, set

    C = 3^max(2n,n+2)
    X = 2·3^i
    Y = 3C + 3·3^j.

Both exteriors use the same period-143 ether in laboratory
coordinates. For the common padding, first site and western timer use

    L = 22·(3C+3·3^n) + 1
    P = 858L
    H = 2L + 4C + 4·3^i.

The negative half is the [March](../counter_race_march/README.md)
timer with parameter H. Its rightmost discrepancy starts at −858H−44
and moves east one site per tick. At tick 858H+55 the high guard at
site 11 is ready. In isolation this field can never trigger the
fixed detector.

The nonnegative half is an inverse preparation of one high bit
against the pure ether. Its target is

    T = 572Y+7
    p = P+286Y+11
    R = p−T = P−286Y+4.

R is its rightmost discrepancy at tick zero. No earlier reading on
a ray strictly east of R can see the preparation. The conservative
padding keeps the entire backward construction away from the western
timer. At tick T the **whole row** equals the isolated western timer
at that tick with just site p set to one. In particular the five cells
starting at p−1 are now `11100`, a fresh phase-25 front.

Every length has one common finite interval containing both edits.
Changing i affects only negative sites, changing j affects only
nonnegative sites, and all (n+1)² operand pairs at length 2n give
different physical rows. Distinct binary words of the same weights
can encode the same pair.

## Reader and alarm

The ten instructions are exactly the [Grid table](../counter_race_grid/README.md).
The external reader starts at P, using a fixed dock O = P−858X.
Its initial relative position 858X and its coincidence test against
O−1 supply unbounded external position storage. Its speed is at most
one. Its finite control adds one bit to distinguish the first pass.
Until the first BACK it spends 286 extra ticks on each transit to
a debit. Each instruction still costs between 1 and 857 ticks.

The d-th debit test after ENTER reads site P+286d+11 at 572d+7,
for 1 ≤ d ≤ Y. On each success, the next tick writes one a site to
the east. CREDIT reads that write on completed triples. The first
terminal debit reads p at T. The actual one there is precisely the
bit needed to launch the return. At T+17 the reader is at BACK.

After the first transfer, the new Y is M = C + 2·3^i + 3^j. At each
later pass let m = M / 3^s for 0 ≤ s ≤ min(i,j) + [i=j]. The terminal
sample is at

    t = 286Y + 858·(Y+2X−m) + 286m + 7
    site = O + 286m + 11.

Each such sample is a one, including on a rejected input. The live
program label selects BACK, STOP or GROW at that one. GROW increments
X forever without reading it again. The fixed `0011` detector on sites
−2 through 1 first fires at 858U+26 if U ≤ H and stays silent forever
otherwise, with U = 2L + 4·(Y/3). This comparison is equivalent to
j ≤ i. The source decision precedes any alarm. The accepted language
is nonregular by Grid's independent-half argument.

The result uses a special register family and a fixed program.
The reader is external, and the launch time is encoded from Y. These
limitations leave general two-counter universality open.

## Replay

| Word | First terminal test T | Later endpoint ticks | Decision | First 0011 |
|---|---:|---|---:|---:|
| 00 | 48055 | 82375, 93815 | 93816 | 3495518 |
| 01 | 51487 | 88095 | 88096 | never |
| 10 | 48055 | 86951 | 86952 | 3495518 |
| 11 | 51487 | 92671, 106399, 110975 | 110976 | 3502382 |

For 01 and 11 the physical first terminal event is identical, at
site 1725449. Changing the left field and dock changes all later tests.
For 00 and 01 the reader and western field agree up to tick 48055.
The raw sample then takes opposite branches at site 1723733.

```sh
lake build Rule30.CompassGrowthCounterRaceImpulseResult
python3 -m research compass_growth_counter_race_impulse 11
python3 -m research compass_growth_counter_race_impulse 01
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_impulse.py'
```

The replay inverse-prepares the eastern rays used by the reader and
evolves them by ordinary packed Rule 30 through 286Y + 858·(Y+2X) + 26.
It compares the entire retained strip at T against the target and
evolves the erased copy separately. It checks every observed instruction
against an independent interpreter. To avoid simulating millions of
irrelevant sites the distant alarm check propagates sets of five-cell
prefixes over all possible upper tails, skipping repeated sets at the
same phase. It directly checks the final 55 ticks of an isolated
western timer. The full spatial isolation, every earlier dark tick and
permanent silence after the guard are proved in Lean.

The [Lean entry point](../../../Rule30/CompassGrowthCounterRaceImpulseResult.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse`.

- `encoded`, `uniform`, `separate`, `faithful` certify the input fields.
- `Valid.contact`, `Valid.fresh`, `Valid.veto`, `Visit.caught` and
  `Visit.echo` track the one-site source and its removal.
- `At.advance`, `Follows.actual`, `Pass.scans`, `Pass.returns` and
  `Pass.handoff` give the instruction simulation and reader path.
- `realizes`, `classification`, `hardAlarm`, `stops`, `grows`, `trigger`,
  `echo` and `deep` give the language, timing and causal statements.
