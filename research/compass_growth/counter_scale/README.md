# Nonperiodic returns on a growing two-counter orbit

A fixed Rule 30 launch accepts arbitrary nonnegative X,Y. Each
successful pair of X decrements produces three Y increments.
A leftover X produces one Y and selects a corrective increment.
The machine copies Y back and repeats. At the start of successive
expansions the X values satisfy

```text
m₀ = X + Y + 1
mⱼ₊₁ = ⌈3mⱼ/2⌉
```

The correction decision is read from a **new Rule 30 write following
a live X-zero test**. The sequence of these decisions is provably
**not eventually periodic**, for every input. There is no list of
future labels or selected launches in the seed.

Changing just the zero successor of `oddX` to HALT gives a stopping
variant. It completes exactly v₂(X+Y+1) returns before taking that
branch, where v₂ counts factors of two. This permits arbitrarily
many completed growth rounds before the halt test.

## What is simulated

The program uses [Two.step](../../../Rule30/TwoMachine.lean) and starts at
`putX`, so even (0,0) launches a positive first round. Every DECJZ
and INC has its own positive observation interval.

| Label | Instruction | Nonzero | Zero |
|---|---|---|---|
| evenX | DECJZ X | first | testY |
| first | INC Y, go to oddX | | |
| oddX | DECJZ X | second | correct, or stop in the stopping variant |
| second | INC Y, go to third | | |
| third | INC Y, go to evenX | | |
| correct | INC Y, go to testY | | |
| testY | DECJZ Y | putX | evenX |
| putX | INC X, go to testY | | |
| stop | HALT | | |

The expanding orbit has unbounded registers. The program counter at
the final X test is evenX or oddX according to the parity of m. Both
cases have balances (0,⌊3m/2⌋). Their two distinct successors preserve
these balances and differ by whether another Y increment is pending.

The limitation is significant. The observer uses an unbounded
geometric index m and computes the next index as ⌊3m/2⌋ plus the
measured correction. It uses growing sampling delays and spatial
windows. The scale has a separate snapshot decoder. The stopping
variant senses a moving site and halts on every input. Neither variant
supplies general program control or a stationary halt detector.
The [stationary detector](../counter_wave/README.md) handles
a different, bounded-mass transfer.

## Launch and live observations

Use the single 1 as reference. A physical site t+r at tick t is
called ray r. In this frame each update reads r, r+1, r+2, so a
retained upper suffix evolves exactly without any lower data.

For launch index m, choose the odd [track](../counter/README.md)
size 2⌊(5m+3)/8⌋+1. This gives room for both legs. Let P be its
level-zero period, r and a its active and auxiliary rays, and F the
final marker age. In the reference frame they are P=2ⁱ, r=−D(i),
a=−D(i+1) and F=⌊(−r−1)/2⌋. Define H=2m+⌊m/2⌋.

| Reference launch | Ages s | Active bit | Action |
|---|---|---|---|
| (6m−1)P | F−2m−1 | 1 | Optional corrective INC Y |
| (6m−1)P | F−2m through F | 1 | Copy Y to X |
| 6mP | F−H through F | 0 | Expand X to Y |

Install the entire finite moving row from reference time
(6m₀−1)P+F−(2Y+1). Both exterior tails are blank. Each observation
recovers age s from the first 1 above r at ray −2s. The index and
age recover the balances by dividing the elapsed expansion into
five-instruction groups, or the copy into two-instruction groups.

At a test the bit at r+2 is high exactly when the tested register
is zero. One tick later Rule 30 writes the old active bit XOR that
flag. Unchanged active bits take one tick. A Y-zero changes 1 to 0,
and the next expansion starts P−H ticks after that test. An X-zero
changes 0 to 1 and sends its marker to a across a clear gap. After

```text
L = ⌊(−a−1)/2⌋ − F + 1
```

ticks, the complement of the new bit at a supplies the correction b.
This happens strictly before the next instruction window. The
observer selects n=⌊3m/2⌋+b. To measure the remaining wait it uses
the current launch coefficient 4⌊3m/2⌋+2b, which equals 6m on
the unedited orbit. It goes to launch (6n−1)P(n) at age
F(n)−2n−b. This consumes the value just written at a.

A separate decoder reads the time from the phase taps of one
snapshot and locates its unique launch interval. At precision w
with 2ʷ above the interval, radius D(w−1) suffices. The decoder
takes no clock, source registers, previous index or left endpoint.

## Two proofs about control

**Nonperiodicity.** Suppose the measured choices repeat with period
p>0 after some point. Then the positive differences dⱼ=mⱼ₊ₚ−mⱼ
would satisfy 2dⱼ₊₁=3dⱼ forever because the corrections cancel.
Every term would be even. Halving all terms gives the same recurrence
with a smaller positive first value, contradicting descent.

**Late stopping.** Write m₀=2ᵈu with u odd. The first d expansions
are even, so each trades a factor of two for a factor of three.
The next expansion begins at 3ᵈu, which is odd. Lean excludes
every earlier stop, including all ordinary instructions within the
legs. The formula for d plays no part in the launch or sampling.

## Interventions

These checks are separate from the unedited run.

* Erasing both copies of the X-zero marker cancels the active write,
  reverses the auxiliary outcome and changes the sampling command to
  one more ordinary tick.
* For m≥2 the two possible launch coefficients differ by two. At
  the completed write the opposite phase is identical strictly above
  a. Replacing the finite lower region where the phases differ changes
  the target and gives the full alternate continuation forever under
  the same observer. This intervention can change multiple cells.
* When the alternate target's active ray lies strictly above a, a
  single flip at a suffices through its next X-zero. On input (0,0)
  the m=3 test is at tick 4293. Flip only physical site 4270 at tick
  4295. The unedited successor is correct(0,4) at scale 5. The edited
  successor is testY(0,4) at scale 4. All 20 redirected visits, from
  tick 6077 through tick 6341, agree with the alternate source path
  ending at evenX(0,6). The single-flip guarantee ends at that test.

## Replay and proof map

```sh
lake build Rule30.CompassGrowthCounterScaleOne
python3 -m unittest discover -s tests -p test_compass_growth_counter_scale.py
python3 -m research compass_growth_counter_scale 0 0 --through 5
python3 -m research compass_growth_counter_scale 0 1 --through 3 --cut
python3 -m research compass_growth_counter_scale 0 0 --through 5 --switch 3
python3 -c "from research.compass_growth.counter_scale.compass_growth_counter_scale import one_site; print(one_site())"
```

The adaptive replay advances a single exact moving suffix. The
`--through` limit bounds the retained launch index. Once the next
index exceeds that limit it stops after sampling the current selector.
On (0,0) through index 5 it observes (1,0,1,1) at indices (1,2,3,5)
through tick 122572. On (0,1) the stopping variant returns through
index 2 and observes the halt at index 3, tick 3913. Separate tests
check the full finite launch, ordinary light cones, the independent
snapshot decoder and both kinds of switch.

Names are relative to `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale`.

| Theorems | Claim |
|---|---|
| `installed`, `instruction`, `prepare`, `loop` | Finite encoding and one ordinary source step per visit |
| `flag`, `decision`, `turn`, `route_live` | Actual zero tests, later selector, marker erasure and scheduling |
| `snapshot`, `physical`, `aperiodic` | Single-row readout and nonperiodic measured choices |
| `first_cut`, `stops`, `arbitrarily_late` | First live halt test after arbitrarily many returns |
| `balances`, `finite`, `alternate` | Equal balances, opposite target and infinite alternate continuation |
| `reroute`, `three`, `endpoints` | Single-site intervention and both complete redirected legs |
