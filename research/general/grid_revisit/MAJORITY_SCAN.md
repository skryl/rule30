# A live carry and a moving period-two oscillator

The [high-digit write](MAJORITY_LEVER.md) has an unbounded continuation on blank memory. The generated odd cell controls the next odd cell and the one after that. A neighboring pair physically oscillates until a nonzero count digit breaks the rhythm. **Both lines move one site west per tick.** Inspecting this construction still requires locating the launch and following its trajectory. It does not give a stationary alarm or establish universality.

The [alternating-strip obstruction](MAJORITY_SCAN_STRIPE.md)
rules out an immediate handoff from the first broken pair to one
stationary receiver, including short delays along either eastbound ray.

## Try a finite board

```sh
python -m research.general.grid_revisit.grid_revisit_majority_scan
python -m research.general.grid_revisit.grid_revisit_majority_scan --weights 1 2 4 --flip 4
```

A single board template holds one literal marker pin and one literal pin per weight. The default marker pin is zero, generating a high at contact. On the default template, an unedited replay gives the following data. A break is indexed by the preceding tick of the failed transition.

| Weighted count | First eight writes | First changed offset | First break | Selected writes at offsets 0, 2, 3 |
|---:|:---:|---:|---:|:---:|
| 0 | 11111111 | none | none | 111 |
| 1 | 00000101 | 0 | 1 | 000 |
| 2 | 11010010 | 2 | 2 | 101 |
| 3 | 00111001 | 0 | 1 | 011 |
| 4 | 11100100 | 3 | 2 | 110 |
| 5 | 00011001 | 0 | 1 | 001 |
| 6 | 11001010 | 2 | 2 | 100 |
| 7 | 00100110 | 0 | 1 | 010 |

The `--flip` argument is a diagnostic intervention after sampling that tick. At count zero, flipping the fourth generated odd cell forces the fifth, sixth and every later odd cell to change. It also breaks the oscillator on the very next transition. The ordinary evolution has no interventions.

## Geometry

Write `i` for the weighted sum, `b` for the marker pin, `S` for the sum of the weights, and `m` for the number of weights. In the moving frame ray `r` means absolute site `t-r`. At the receiver cut `n`, the contact tick `T` and cut are

```text
T = 1542 + 360m + 384S + 48i
n = 2223 + 534m + 608S
```

At contact, ray `n+11` is zero, ray `n+12` is the complement of `b`, and the memory begins at `n+13`. Its state is the result of exactly `i` applications of the same 48-tick clock to a blank half-line. For offset `j` the actual write is ray `n+13+j` at `T+1+⌊j/2⌋`. Consecutive offsets are sampled in pairs.

The finite board can use any last offset `L`. Choosing `L=96S` gives common zero exteriors, width `2237+534m+704S`, and a deadline of `1543+360m+480S` for all those writes. The oscillator test also fits that deadline for `0≤t<48S` with the preceding tick indexed by `t+1`. These bounds are linear in the **sum** of weights. A large binary weight pays its full numeric cost.

## Why the carry persists

Let `p(k)` be the first differing ray of the clock memory after `2^k` periods. The first pins are `0,2,3,6,8,9,11,13,15`. If `i=2^k(2a+1)`, all memory offsets below `p(k)` remain zero and the cell at `p(k)` is one. The generated writes therefore all equal the complement of `b` before the pin, and equal `b` at that first pin. Count zero gives an unbroken sequence on an infinite receiver and on every retained prefix of its finite truncations.

On the odd line, replacing the bit at `T+t`, ray `n+12+2t`, by `c` sends `c` through every remaining clear cell. At the first collision on that line the new cell equals the old memory value XOR `c`. This proves causal reuse even when the changed bit is itself the result of many earlier writes.

The write preserves more than the first difference. With equal marker pins, two counts have equal writes at the first `k` selected offsets exactly when they agree modulo `2^k`. A triangularity argument proves that once the lower memory cells agree, the difference of the next writes equals the difference of the next memory cells. The resulting digits are an invertible code. The construction does not supply a physical inverse decoder to a new counter.

## How the oscillator breaks

Choose `b=0`. At relative tick `t`, consider the pair at rays `n+10+2t`, `n+9+2t`, in that order. When the two immediately western cells are high, Rule 30 maps this pair from `(u,v)` to `(0,¬(u∨v))`. If either western cell is low, the output differs from this prediction. The pair needs one startup tick. From relative tick two onward, an undisturbed pair alternates between 00 and 01. A positive count forces the first wrong transition from tick `1+⌊p(k)/2⌋` to the next tick. This criterion uses only a pair at two consecutive times after following its motion. Other sites and the earlier prehistory have no exclusion theorem here.

## Proof map

All names below are under `Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep`.

| Lean file | Result |
|---|---|
| `GridRevisitMajorityHigherScan` | `divisibility`, `zero`, `first` give the first discrepancy |
| `GridRevisitMajorityHigherScanReuse` | `rewrite`, `forever` give the intervention and all later affected cells |
| `GridRevisitMajorityHigherScanRead` | `read`, `identifies`, `growing` give the invertible residue code |
| `GridRevisitMajorityHigherScanClock` | `silent`, `fire`, `rhythm` give the moving oscillator |
| `GridRevisitMajorityHigherScanBoard` | `Patch.fixed`, `raw`, `linear`, `detect`, `compare` give finite placement and bounds |
| `GridRevisitMajorityHigherScanBreak` | `Patch.continuous`, `interrupt`, `available` express the local failure on actual rows |
