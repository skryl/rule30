# One late raw debit selects a whole accepting continuation

The [Grid program](../counter_race_grid/README.md) uses one
incoming wave to combine two independent operands and read
successive ternary quotients. Its stationary detector compares
arrival times set at launch. The following diagnostic tests how
much causal control one debit still has **during** the run.

For any k,d ≥ 0, start on a rejecting input. Perform the first
merge and k completed quotient passes. At an ordinary positive
D0 test change only the sampled bit. This switch preserves the
reader, its PC, its position and all the X credits. It makes Y
zero. The new wave supports d+1 more return legs and a final
decision to halt. The same stationary `0011` detector, previously
silent forever, reports at an exact finite date.

From the changed cell on, every tick of the reader agrees with
an independently initialized accepting Grid input. The two
trajectories are compared at their respective contact dates.
Their whole rows need not be equal.

## Both depths can vary

Write C(n) = 3^max(2n,n+2) and M(n,i,j) = C(n)+2·3^i+3^j.
Use the following grid choices.

| Role | Size | Indices | Current pass amount |
|---|---|---|---|
| Original | n = k+d+1 | k, k+1 | m = M(n,k,k+1)/3^k |
| Reference | d | d, d | r = M(d,d,d) |

The original amount ends in a ternary two. The reference amount
is divisible by 3 exactly d+1 times and the first nonzero digit
is one. The original has a positive remaining amount when it has
already paid r units. Its unmodified final zero would have gone
to GROW.

Let U,H be the original upper and lower distances and put
T = 858(U−m). At tick T+286r+7 the D0 reader samples site
p = 286r+11. The registers are (r/3,m−r). Both the original
reader and the reference reader at the corresponding test are
in exactly the same state.

The raw bit is zero. The successful debit continues east into
D1 and writes one at p+1. Replacing the sampled zero by one
cancels that write and turns the instruction toward BACK. The
new row represents (r/3,0). The same observer makes the new
choice without a reset.

## Why the shifted alarm is reliable

The upper five-cell word from p−1 through p+3 is `10100`.
After the change it is `11100`, which satisfies the phase-25
front invariant for a complete r-unit input. The lower timer
is still present. The choice of n gives

    U − H = 6 · 3^k
    r + 6 · 3^k ≤ m.

Consequently the rightmost lower discrepancy stays outside the
region needed by the new front, its reader and its alarm. The
proof only needs agreement down to the lowest site in the
remaining light cone of the detector. That required margin
shrinks one site per tick.

Relative to the change, let q(s) = r/3^s for 0 ≤ s ≤ d+1.
The reader visits the following actual source instructions.

| Time relative to the changed bit | Instruction |
|---|---|
| 572(r−q(s)) for s ≤ d | D0 zero |
| 572(r−q(s))+17 for s ≤ d | BACK with X = q(s)/3 |
| 572(r−q(d+1)) | D1 zero |
| 572(r−q(d+1))+1 | STOP |
| 572r+19 | First stationary `0011` |

The pairing proof covers every intervening debit, credit and
bounded movement. The changed row satisfies a positive-duration
simulation from the contact onward. This is a diagnostic state
change, outside the transition rules of the ordinary source.
Both original Grid inputs themselves run without interventions.
The proof supplies no autonomous mechanism for inserting this
bit on a rejecting input.

## Direct checks

The replay evolves two ordinary packed rows from their initial
conditions. It counts actual BEGIN and debit visits, checks both
pre-contact histories and the unedited rejecting continuation,
then flips one bit in the original at contact. It compares the
two readers on every subsequent tick through the first report.

| k | d | Changed tick | Physical site | STOP | First 0011 |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 56635 | 3443 | 61212 | 63518 |
| 1 | 0 | 217939 | 3443 | 222516 | 224822 |
| 0 | 1 | 156163 | 10307 | 174468 | 176774 |

The first example starts from the binary word 01. It retains
four X credits and removes twenty unpaid Y units. The reference
is the empty word, at its own tick 22315. The unedited 01 run
enters GROW at 62356.

Import [Rule30.CompassGrowthCounterRaceGateDepth](../../../Rule30/CompassGrowthCounterRaceGateDepth.lean).
The theorem namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate`.

- `Window.wave`, `Window.flip` and `Window.first` prove the physical
  change, write cancellation and first report.
- `simulation`, `Paired.same`, `accepting` and `exchanged` establish
  the continuation on the changed row.
- `cross`, `future`, `returns`, `terminal` and `unbounded` prove the
  two independent depths and every-tick reader equality.

```sh
lake build Rule30.CompassGrowthCounterRaceGateDepth
python3 -m research compass_growth_counter_race_gate 0 0
python3 -m research compass_growth_counter_race_gate 1 0
python3 -m research compass_growth_counter_race_gate 0 1
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_gate.py'
```

The two larger checks can take tens of seconds. The ordinary
tick count grows exponentially with the grid size.
