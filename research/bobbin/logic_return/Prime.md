# A passive five-state processor in Rule 30

A binary Rule 30 row can carry a five-state register through an arbitrarily
long finite sequence of two commands. Both are permutations. Together they
generate the 60 elements of the alternating group A₅, the group used for
width-five branching programs. The raw commands have different widths and
state-dependent delays. A compiler that selects instructions from input
bits must account for both.

[Lean checks the ordinary forward orbit](../../../Rule30/ComplexityPhysical.lean).
The initial row is a fixed twelve-cell seed followed by the raw instruction
words. Every cell outside that patch is zero. A word of width W occupies
W+12 bits. There is no prefix-dependent rewind of later command data.

## The register and clock

Ray n at tick t is the ordinary cell at site t−n. A trit at cut n records
the two cells on rays n−2 and n−1. It equals 2 when the second cell is high.
When the second cell is low, it equals the first cell. A marker below lists
trits over successive ticks in chronological order.

| State | Marker | X destination | X pulses | Y destination | Y pulses |
|---|---|---:|---:|---:|---:|
| 0 | `20012201220122002121201212` | 1 | 42 | 2 | 122 |
| 1 | `2002121212220` | 2 | 42 | 1 | 122 |
| 2 | `212012` | 3 | 41 | 3 | 119 |
| 3 | `200202000202` | 4 | 42 | 0 | 121 |
| 4 | `20020200212` | 0 | 41 | 4 | 119 |

One pulse is the trit sequence `200212201220`. A raw command receiving a
marker produces the indicated number of whole pulses followed by its next
marker. Any number of earlier pulses passes through each field and returns
the field to its original raw bits after each twelve-tick cycle. This is why
the words can be concatenated literally. The proofs carry the entire unused
suffix forward.

The initial rays 0 through 11 hold the bits of 2884, least significant bit
first. At cut 12 this gives state 2. The third trit of a returned marker is
hot exactly in state 2. Thus after P pulses a single ordinary cell at tick
12P+2 and site 12P+2−11−W reports whether the final state equals 2.
For an empty word it is high at tick 2 and site −9.

## Raw fields

Each command is written as a sequence of five fields. The lengths 14,
20, 34, 48 and 62 correspond to digits 0 through 4.

| Digit | Bit width | Least significant bit first |
|---|---:|---|
| 0 | 14 | `0x3e28` |
| 1 | 20 | `0xf8ba8` |
| 2 | 34 | `0x3e2f18ba8` |
| 3 | 48 | `0xf8bc62f18ba8` |
| 4 | 62 | `0x3e2f18bc62f18ba8` |

* X is `222212112222212121212112`, occupying 690 rays.
* Y is `212312044121112212112` followed by two copies of X, occupying
  2,018 rays in total.

[Board locality](../../../Rule30/ComplexityBoard.lean) makes equal-width
alternatives useful for input programming. Replacing an earlier word with
one of the same width, or replacing an arbitrary later word, preserves
every initial bit of the selected segment. If each segment selects between
two equal-width alternatives according to one Boolean input, each raw site
is a constant, an input bit, or its negation.

## Finding the second permutation

The first permutation is a five-cycle. Powers of that cycle and previously
known affine transformations of the five states generated only 20
permutations. To search for another generator, track the first departure
from the clock in single ticks rather than discarding fractional pulses.
Retain a bounded prefix of the changed marker, including its phase on the
clock. In the discovery run the cap was 25 trits and the legal continuation
window was 11 trits. A search state assigns each retained profile the label
it reaches after enough copies of X, or marks it unavailable.

Prepending a raw field pulls this assignment backwards through that
field's transition table. If fewer than five labels remain, no further
prepending can recover a permutation. Searching the surviving assignments
found the 21-digit prefix of Y. The independent replay below starts from
the five displayed markers directly and only uses legality of five-trit
windows. The proof does not depend on completeness of the search.

## Checks and scope

The [open-edge checker](../../../Rule30/BobbinLogicTailPrimeCheck.lean)
splits each longer field into short pieces and checks every relevant
continuation. Its [X](../../../Rule30/BobbinLogicTailPrimeX.lean) and
[intermediate Y](../../../Rule30/BobbinLogicTailPrimeZ.lean) certificates
are evaluated by the Lean kernel. An independent Python replay enumerates
the legal five-trit edges from all ten-bit binary light cones.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime.py
lake build Rule30.ComplexityPhysical
~~~

The microcode establishes a finite-state resource. Balanced words allow a
common output time and site. An initially supplied program still limits the
number of commands, and state 2 can occur before the final read. This
construction by itself supplies neither an all-time halting alarm nor
unbounded working memory.

## A two-site instruction generating the full symmetric group

The [switch](../../../Rule30/BobbinLogicTailPrimeSwitchProgram.lean)
changes the state by one of two permutations. Both settings take 9,432
ticks and occupy 13,472 raw cells. The two permutations generate all
120 rearrangements of the five states. The theorem `Switch.symmetric`
constructs a command string for any permutation.

| Entering state | Input 0 | Input 1 |
|---|---:|---:|
| 0 | 2 | 2 |
| 1 | 1 | 0 |
| 2 | 3 | 3 |
| 3 | 4 | 1 |
| 4 | 0 | 4 |

For a low-level switch, substitute either field 2 or fields 0,1 in a
34-ray gap between the same [prefix and suffix](../../../Rule30/BobbinLogicTailPrimeSwitch.lean).
At phase two these alternatives differ in just one physical cell. Their
delays differ. An [eleven-part instruction](../../../Rule30/BobbinLogicTailPrimeSwitchProgram.lean)
balances them using two switches, one with each polarity. All other
parts are constants.

The [two-site placement theorem](../../../Rule30/BobbinLogicTailPrimeSwitchBoard.lean)
holds on a blank exterior. Number the commands from j=0. The raw bit at
site −4837−13472j equals input j, and site −12237−13472j carries its
complement. Every other cell stays fixed when that input changes.
After n commands, one cell at tick 12+9432n and site −23−4040n is high
exactly when the current state equals 2.

The following run starts in state 2 and visits 3, 1, 1, 0 and 2.
The raw answer at site −20223 is high at tick 47172. The marker trace
is a diagnostic check on the same orbit.

~~~sh
make orbit_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_switch 01010
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_switch.py
lake build Rule30.BobbinLogicTailPrimeSwitchBoard
~~~

## One unsigned cell per instruction

The [single-cell version](../../../Rule30/BobbinLogicTailPrimeFingerBoard.lean)
uses a different pair of permutations of the same register. Every instruction
takes 6,780 ticks and uses 9,586 cells, including just one variable cell.
Input j is copied directly to site −6591−9586j. The other 9,585 cells
of that instruction have the same fixed pattern for both inputs.
The proof of `Finger.only_port` covers the whole infinite row.

| Entering state | Input 0 | Input 1 |
|---|---:|---:|
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 | 4 | 4 |
| 3 | 0 | 3 |
| 4 | 3 | 0 |

The two alternatives exchange exactly two destinations. The
[program proof](../../../Rule30/BobbinLogicTailPrimeFingerProgram.lean)
shows how to generate any of the 120 permutations. The word `00100`
swaps 1 and 2 and `11010` swaps 0 and 1 while cycling 2 → 4 → 3 → 2.
The input-dependent part uses fields 0,1 for input 0 and field 2 for
input 1. After a fixed two-tick shift the two possibilities differ only
at local offset 7. The [alignment theorem](../../../Rule30/BobbinLogicTailPrimeFingerPhase.lean)
places this offset 6,555 cells into the instruction. The surrounding
eight fixed operations balance all state-dependent delays at 565 pulses.

Starting in state 2, after n instructions the raw cell at tick 12+6780n
and site −23−2806n is high exactly when the register is again 2.
The word `00000` visits states 2, 4, 3, 0, 1 and 2 in order. Its output
is high at site −14053 at tick 33912. Reading all intermediate
markers is optional. They give an independent test of the register
trajectory.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_finger 00000
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_finger.py
lake build Rule30.BobbinLogicTailPrimeFingerBoard
~~~

## The five states can also drive a counter

The [weighted processor](../../../Rule30/BobbinLogicTailPrimeWeight.lean)
retains two values between commands. State a is the five-state marker,
and the natural number i is the number of complete clock pulses preceding
the marker at the scheduled command boundary. The count has no fixed
upper bound. A computation starting at zero needs at least i increments
to reach i. The 36-cell header initializes state 2, count zero.

| Opcode | Effect | Width | Ticks |
|---|---|---:|---:|
| `0`, `1` | Apply the corresponding permutation, preserve count | 9,586 | 6,780 |
| `+j` | Increment exactly when a = j | 12,940 | 9,144 |
| `-j` | Decrement exactly when a = j | 11,788 | 8,316 |
| `?` | Expose i > 0 in a single cell, preserve both values | 8,912 | 6,216 |

The five choices j = 0,…,4 have the same width and scheduled duration.
For example, `+j` emits 763 clock pulses when a = j and 762 otherwise.
After 762 pulse times, the extra pulse has become part of the new count.
A matching decrement requires i > 0. The
[script theorem](../../../Rule30/BobbinLogicTailPrimeWeightProgram.lean)
checks every prefix under this condition.

A [read](../../../Rule30/BobbinLogicTailPrimeWeightProbe.lean) starting
at tick t and ray n has a high cell at tick t+192, ray n+265 exactly for
a positive count, independent of the five-state register. At tick t+6216
both registers are available again on the same orbit. The
[ordinary row](../../../Rule30/BobbinLogicTailPrimeWeightBoard.lean)
stores each `0` or `1` argument in one literal bit, including when
arithmetic and read commands intervene. Every read time and site follows
from the instruction schedule. The available instructions let the state
control the count. The next section adds a control path with a bounded count range.

The example below reports `010`. It reads zero, increments because
the state is 2, reads positive, switches to state 4, decrements
conditionally on 4 and reads zero again.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_weight '? +2 ? 0 -4 ?'
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_weight.py
lake build Rule30.BobbinLogicTailPrimeWeightBoard
~~~


## Driving the next state from the count

Two active instructions use a short fixed field that changes while the
clock arrives. A [314-cell switch](../../../Rule30/BobbinLogicTailPrimeWeightSmall.lean)
takes 216 ticks. For counts 0, 1 or 2 it swaps states 1 and 3 exactly at
zero and preserves the count. It accepts these two incoming states.
A [separate reset](../../../Rule30/BobbinLogicTailPrimeWeightReset.lean)
returns any of the five states to 4 in 132 ticks while preserving any
natural count.

The [second switch](../../../Rule30/BobbinLogicTailPrimeWeightSix.lean)
starts in state 4. At tick 184 and width 264 it yields state 3 at zero
and state 1 at every positive count. It returns the count capped at 5.
The kernel checks the exact behavior even for arbitrarily many incoming
pulses. After six full pulses, the following trit is hot both when the
marker has just arrived and when more pulses remain. This shared prefix
already forces the capped output.

The [carry adapter](../../../Rule30/BobbinLogicTailPrimeWeightTrigger.lean)
connects this switch to the ordinary arithmetic carry. It begins at carry
zero, uses the two fields `22` to enter register state 4, runs the switch
and uses `010000` to translate the result to a carry. The complete
instruction occupies 422 cells and takes 292 ticks. The result is

| Input count | Output count | Output carry |
|---|---:|---:|
| 0 | 0 | 1 |
| 1 through 5 | Unchanged | 0 |
| 6 and above | 5 | 0 |

The next arithmetic instruction can consume the generated carry directly.
The compiler prepares its continuation for the common elapsed history.
This preparation can change multiple initial cells, so the single-cell
placement theorem for passive programs does not automatically extend
across these switches. The trigger gives a complete example of the
[three-position sweep interface](../../../Rule30/ComplexityTrigger.lean).
To use this approach for arbitrary widths, the exact count range and the
input placement both need to scale.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_trigger
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_trigger.py
lake build Rule30.BobbinLogicTailPrimeWeightTrigger
~~~

## Six positions and a single toggled ray

The [larger trigger](../../../Rule30/BobbinLogicTailPrimeWeightTwelve.lean)
preserves every count from zero through eleven. Its carry starts at zero
and leaves high exactly at count zero. This doubles the supported sweep
size to six positions. The entire command takes 306 ticks and 450 cells.

| Stage | Cells | Ticks | Effect |
|---|---:|---:|---|
| `000212` | 130 | 84 | Carry zero to marker 0 |
| Active field | 162 | 114 | Deliver all twelve cases to one common exit |
| `201010000` | 158 | 108 | Return the original count and its zero flag |

One useful search constraint came from driving the middle field with
the repeated 12-tick clock Q. The 162 raw cells at ticks 140 and 152
differ in just ray 3, counting from zero. This condition applies to a
reference trajectory during the search. Nobody flips a cell during
execution. A candidate field can be grown one ray at a time by checking
the two reference values on each new ray. Testing for a long patch of
repeated Q at the exit then narrows the search for viable marker paths.

The [general checker](../../../Rule30/BobbinLogicTailPrimeWeightRange.lean)
checks the common preloaded field against each legal input count
independently. It proves that all continuations see the same scheduled
start time and the original following payload. The single-ray search
constraint plays no part in the correctness proof. The
[additional saturation proof](../relay/TWENTY_THREE_PRIME_SATURATE.md)
shows that every count of twelve or more returns exactly twelve.
A static thirteen-entry table can classify the resulting score and
drive another signed operation. A construction covering every requested
range with polynomial width and controlled input placement remains open.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_range
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_range.py
lake build Rule30.BobbinLogicTailPrimeWeightTwelve
~~~

## Ten positions using gaps of one or two

The [sparse sensor](../../../Rule30/BobbinLogicTailPrimeWeightSparse.lean)
uses these nineteen physical counts in order.

~~~text
0  1  3  4  6  7  9  11  12  13  14  15  16  17  18  19  21  23  25
~~~

On the first count the sensor returns 2 and sets the carry. On every
other count it returns the previous count plus two and clears the
carry. A following debit of two moves each unselected state back one
position. For example, count 21 yields 21 at the sensor exit, then 19
after the debit. Count 19 yields 20 at the exit, then 18. The selected
zero case can use its carry to enter a later position determined by a
branch instruction.

This flexibility avoids having to preserve every incoming delay. The
same 854-cell device runs in 576 ticks in all nineteen cases. The
[replay](../../general/complexity/sparse.py) checks the endpoints and
combines this sensor with arithmetic instructions. The theorem leaves
the response to unlisted counts open. Finding such sequences of
unbounded length under polynomial resource bounds is still open.

## Candidate for sixteen positions

The [periodic field experiment](bobbin_logic_return_tail_prime_pilot.py)
provides a longer schedule. Its 31 count positions run from 0 to 155.
It returns 8 with carry at zero. At each of the other positions it
returns the preceding count plus 10 and clears the carry. It occupies
5,294 cells and takes 3,558 ticks.

A short recipe generates its active field. Drive a reference field
with repetitions of the 12-tick clock Q. At tick 1,868 specify a 28-cell
prefix followed by nine copies of a 206-cell pattern and a 52-cell
ending. In the notation of the replay, each copy is
`AABABBABABAABBAAB`. Letter A adds 14 cells, and B adds 10 while
changing the phase by six. The ending is `AABA`. Reversing the
known clock history gives a single initial field for every input.
The periodicity here describes the field at the reference tick.

The replay checks the open input boundary and samples all 31 results
and their following payloads on ordinary Rule 30 orbits. These checks
are computational evidence. The ten-position construction above has
the Lean proof. Whether additional copies support arbitrarily many
positions remains open.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_pilot
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_pilot.py
~~~

### What repeats exactly

The [pilot proof](../../../Rule30/BobbinLogicTailPrimePilot.lean) covers
the late side of this interaction at every length. Four ticks after
the reference cut the repeated pattern is the passive tile sequence
`0022033`. The 28-cell prefix needs just one incoming pulse in phase
eight to produce the short marker `1222` after two more pulses.
Three copies of the pattern convert it to `2001220122012220212`.
Each further copy transports that same marker by 206 rays in 156 ticks
and preserves any preceding pulse count. The proof also restores an
arbitrary prepared continuation.

This is a saturation condition. Any two inputs still supplying a whole
clock period at the cut give the same response from this part. The
31-position sensor exploits earlier arrivals, when the pattern is
still evolving toward that cut. The outstanding question is how to
control those earlier arrivals across increasingly many copies.

### A 48-ray alternative with two boundaries

The shorter word `010` also transports a pair of markers at a common
speed. [Wave.pump](../../../Rule30/BobbinLogicTailPrimeWave.lean) proves
that each copy adds three pulses, or 36 ticks, to either
`2002020202122` or `20020200212212`. Fixed exits of 124 rays restore
the two ordinary register labels in either orientation. `Wave.output`
allows arbitrary counts and preserves the next instruction. On the
late side the seed's `1222` marker enters the first class after two
copies.

There is a companion finite-state calculation on the early side.
Take the reference cut four ticks after the seed is specified, when
the clock has reached phase zero. Use the 48 literal bits of `010`
in each repeated section. Let R be the reversal of Q and H its first
eight trits. The reverse trace at section k, starting with k = 1,
has prefix

```
R^(k−1) H u
```

where u belongs to a fixed set of 287 strings of length 13. In
particular the trace matches the clock for at least 12k−4 ticks
backward. This gives a linear bound on how much of a rewind can affect
the initial cells.

[The verifier](bobbin_logic_return_tail_prime_wave.py) derives the
starting u directly from the seed. Rewinding the next section by R
leaves its raw cells intact and produces R. For each u, rewinding by
H followed by u produces R followed by H and one extra trit. All
possible twelve earlier trits give a new thirteen-trit residual when
combined with that extra trit. The verifier computes these images using
two bit masks per temporal word, merging identical images at each ray.
It exhausts the 3¹² possible continuations without any legality
assumption. The resulting graph closes after 2,478 edges.

The reverse calculation is an executable finite certificate, separate
from the forward Lean theorem. The earlier data arrival may interact
with the field before it reaches the two stable classes. A general
law preserving the timing data in this interaction remains open.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_wave
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_wave.py
~~~

### Nonmonotone schedules

[The scan experiments](bobbin_logic_return_tail_prime_scan.py)
let the timing corrections depend on the marker left by the arriving
pulse. This allows the count to move back and forth as the logical
program advances. The 58- and 74-position schedules use a 61,094-ray
passive entrance producing the same 2,333-trit prefix after 3,421
pulses. A shorter entrance for 59 positions grows 40 trits into a
prefix of at least 2,100 trits. The active fields all use the seed
followed by copies of the 48-ray body.

| Count positions | Bodies | Sensor width | Ticks | First | Shift |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 58 | 226 | 91,254 | 61,872 | 8 | 35 |
| 59 | 225 | 45,384 | 30,252 | 5 | 31 |
| 74 | 442 | 114,006 | 78,012 | 5 | 27 |

For a schedule with positions p, the entrance p[0] = 0 returns the
first count and sets the carry. Every other p[i] returns p[i−1] plus
the shift and clears the carry. For example, the 58-position schedule
starts with 0, 27, 14, 37. Input 14 produces label 4 with count 26.
Its correction adds 36 to yield 62, which is 27 plus 35.

[Wave.Balance.run](../../../Rule30/BobbinLogicTailPrimeWaveBalance.lean)
proves the physical correction for all counts. Two pairs of markers
travel through a pair of bodies in either five or six pulses. Changing
the coding between two regions of u and v pairs gives extra counts
0, 0, 2+u+v, 1+u for labels 1 to 4. The carry is high just on label 2.
The three schedules use (u, v) = (35, 137), (9, 126) and (3, 298)
in table order.

All 191 entries were checked with open continuations and replayed on
ordinary Rule 30 orbits with a following payload. The 59-position
schedule is now [verified in Lean](../../../Rule30/ComplexityThirty.lean)
and supports arbitrary finite layered 30-state programs with precomputed
initial fields. The 58- and 74-position schedules are still experimental.
There is no general construction here for arbitrary widths.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_scan --all
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_scan --medium --all
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_scan --long --all
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_scan.py
~~~

### A four-bit count on a periodic supply

The [rotor](../../../Rule30/BobbinLogicTailPrimeRotor.lean) needs 3,012
specified cells, zeros to their right and repetitions of field A to
their left. Field A is the 14-bit word `0x3e28`, read low bit first
toward the left. The [readout proof](../../../Rule30/BobbinLogicTailPrimeRotorRun.lean)
gives these five cells on the same ordinary orbit for every i ≥ 0.

| Signal | Tick | Physical site |
| --- | --- | --- |
| Wrap | 1,401 + 9i | −1,915 − 5i |
| Bit 0 | 1,463 + 9i | −2,421 − 5i |
| Bit 1 | 1,463 + 9i | −2,046 − 5i |
| Bit 2 | 1,463 + 9i | −2,127 − 5i |
| Bit 3 | 1,463 + 9i | −1,554 − 5i |

The four simultaneous cells carry the ordinary binary representation
of (11 + i) mod 16. The wrap cell is high precisely when those four
bits will be zero 62 ticks later. This moves five sites left every
nine ticks. The wrap repeats forever. It gives a timing reference,
with no program-dependent stop condition.

The proof checks the first 1,506 trits from the literal cells. After
16 copies of A the outlet presents 12 clock pulses followed by the
same 1,506 trits. All unused repetitions of A are restored at tick 144.
This closes the induction. A separate local calculation verifies each
of the 80 individual samples that suffice for one period.

[The search](tail_charge.cpp) starts with the 40-trit output of the
same short entrance used above. It repeats A until the available
trits and partial final ray repeat, then inserts one B, the 20-ray
field. The search finds periods 4, 8 and 16. Twenty-two insertions
produce the 1,506-trit marker. [The replay](bobbin_logic_return_tail_prime_rotor.py)
recovers all 3,012 initial cells from tick 41,652 of the longer
64,764-cell board. This gives the origin of the seed independently
of the Lean proof, which checks the compact orbit directly.

Exchanging A and B in the search reaches 150,000 known trits after
112,450 pulses beyond the entrance. A long known prefix alone does
not give a register of that many independent bits. Unbounded growth
and usable control of higher digits remain open.

~~~sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_charge.cpp -o /tmp/tail-charge
/tmp/tail-charge A 23
/tmp/tail-charge B 19 150000
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_rotor --extended --count 1234
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_rotor.py
~~~

### Why a fixed delayed copy has a limit

[Invariant.rigid](../../../Rule30/BobbinLogicTailPrimeInvariant.lean)
covers any fixed word of the five passive tiles. Suppose the output
starts with g clock periods, g positive, and thereafter copies the
input exactly with that delay forever. Then the input was pure clock.

To see why, divide time into blocks of 12g ticks. Store just the raw
bits in the field and the most recent input block. The inverse scan
recovers the previous raw bits. The output at that cut recovers the
previous input block under the delayed-copy assumption. Each snapshot
therefore has a unique predecessor, and the pure clock snapshot
precedes itself. Once a trace leaves that snapshot it cannot return
or cycle. A finite field has only finitely many snapshots.
`Invariant.escape` bounds the number of matching blocks for either
register marker by 2^width times 3^(12g). The rotor returns a
**finite** prefix with a recurring wrap pulse. Its later trits can
differ freely.

### A stationary receiver with sixteen simultaneous outputs

[Receiver](../../../Rule30/BobbinLogicTailPrimeRotorWeighted.lean)
connects the weighted literal input stage to that moving register. Each
input bit appears at one raw cell on a finite board with zeros on both
sides. The weights are nonnegative integers. Write n for the number of
inputs, S for the sum of all weights, and V for the sum of the weights
of the high inputs. The board has 30,122 + 534n + 928S cells.

Start at tick 18,940 + 360n + 480S and sample site −10,967 every
168 ticks. The first V samples are high. The next is low, **and at
that same tick** all 16 Boolean functions of the two low bits of V
are visible on sites −8,972 through −8,948. For a truth table f,
its bit numbered V mod 4 is at site −8,948 minus the offset below.

| Truth table in hex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Offset | 2 | 6 | 24 | 21 | 20 | 18 | 9 | 22 | 4 | 3 | 5 | 0 | 7 | 10 | 1 | 19 |

For instance, XOR of the two bits is at site −8,957, and AND at
−8,952. Both are raw cells. The observation still uses a scheduled
first low. The theorem leaves off-clock and later readings unrestricted.
It does not give a halt detector or a command that consumes those bits.

[Feed](../../../Rule30/BobbinLogicTailPrimeRotorFeed.lean)
takes an unbounded incoming train of 5V pulses followed by the ordinary
false carry marker. The same passive supply turns it into a delayed
rotor. To see where the fixed locations come from, increase V by four.
This adds 240 ticks of input delay. Three full rotor turns add another
432 ticks and move the cut by 672 rays. The total time and ray changes
agree, so the physical sites stay fixed. [Table.first and Table.read](../../../Rule30/BobbinLogicTailPrimeRotorTable.lean)
handle the four residual phases and every earlier scheduled check.
The simpler [Post](../../../Rule30/BobbinLogicTailPrimeRotorPost.lean)
timing variant also exposes a divisibility bit 62 ticks ahead of the
binary result, using a longer interval.

The [AVX replay](bobbin_logic_return_tail_prime_receiver.py) samples
the entire fixed schedule through S before finding the first low. With
weights 1,2,4,8 and input 13, the first low is at tick 29,764. The
truth bits in ascending table order are 0011001100110011.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_receiver --value 13
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_receiver.py
~~~

### Finding the answer row without a clock

An alternative launch uses a longer field. From tick zero, watch
sites −10,984 through −10,970 for the single word
**010100011111001**. Its first occurrence picks out the answer row.
The sixteen truth bits are at the very same fixed sites listed above.

[Live.earliest](../../../Rule30/BobbinLogicTailPrimeRotorLive.lean)
proves this with the repository's ordinary `Detector`. Even just the
two ends of the word suffice. They agree on every earlier tick, and
the first disagreement produces the entire word. On a pure spatially
periodic field of period fourteen the word is impossible at all times.
For a weighted input there is no restriction on later occurrences.
Every input gives an answer, so this detector locates a result and
does not signal acceptance or halting.

[Start](../../../Rule30/BobbinLogicTailPrimeRotorStart.lean) checks
the initial boundary through warmup.
[Break](../../../Rule30/BobbinLogicTailPrimeRotorBreak.lean) proves
equality while the incoming pulse train is still present, then checks
the final approach one tick at a time. The total board width is
102,939 + 2,550n + 3,616S. The first word occurs at tick
65,740 + 1,656n + 2,208S + 168V. Both input positions and the fixed
budget use the weights alone.

The same example with weights 1,2,4,8 and input 13 now takes 107,668
ticks. The replay requests the two stationary windows at every tick
through the worst-case bound, then takes the first disagreement. A
second AVX check searches directly for the literal fifteen-cell word.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_receiver --continuous --value 13
~~~

### A fixed marker for acceptance

For a [positive-literal five-state program](../../general/complexity/POSITIVE.md),
the new receiver accepts exactly when the word **010100011111001**
appears at sites **0 through 14**, at any time. The program starts at
label 2. Ending at any other label accepts. The formula compiler uses
this polarity by reversing the target of its permutation program.
Every site in the initial row is a constant or a positive copy of an
input bit.

[Amplifier.release](../../../Rule30/BobbinLogicTailPrimeAmplifier.lean)
uses the tiles `004233`, followed by d repetitions of `33`, then
`0000`. The resulting marker is always M0. The pulse gain is 15 + 5d
for an accepting label, 15 + 6d for label 2. The
[program](../../../Rule30/BobbinLogicTailPrimeRotorProgram.lean)
chooses d = 5 and adds a short alignment field depending only on
length. On blank exteriors, [the first report](../../../Rule30/BobbinLogicTailPrimeRotorBarrington.lean)
then arrives 168 ticks later on rejection than on acceptance.

To turn that gap into an all-time test, choose D 48 ticks after the
early report. Replace only the initial sites west of −D. They cannot
influence the observation window through D. On a late outcome the
[two boundary bits](../../../Rule30/BobbinLogicTailPrimeRotorCapSignal.lean)
needed to prepare this patch have the same twelve-tick sequence for
every assignment. Rewinding a checkerboard against this sequence
produces the patch using only D. By tick D the rejecting branch has
a checkerboard up to and including site zero. Its high at zero
[persists forever](../../../Rule30/BobbinLogicTailPrimeRotorCap.lean),
regardless of everything farther east. The word starts with a low,
so it can never appear on that branch.

[Acceptance.circuit](../../../Rule30/BobbinLogicTailPrimeRotorAcceptance.lean)
gives an explicit many-one reduction for layered Boolean circuits of
logarithmic depth. If 2 to the power of the depth is at most nᶜ,
then D ≤ 350,000 n²ᶜ. The west is a fixed checkerboard before −4D and
the east is blank beyond 500,000 n²ᶜ. The assignment determines
neither bound. A true circuit first rings at D − 48. A false circuit
remains silent at all times. The finite circuit is supplied at launch.
A universal interpreter would still need a way to reuse computation
without an input-specific bound on the number of steps.

For the single atom x, the [replay](bobbin_logic_return_tail_prime_alarm.py)
uses the commands x, x, 0, x, x. The two assignments differ at just
four sites, 41061, 50647, 69819 and 79405. A true input rings at
tick 162190. A false input would ring at 162358 on a blank background.
The patch takes effect at 162238 and suppresses that report. The
regression test checks the first 4097 post-cutoff highs. The all-time
conclusion comes from the proof.

~~~sh
make orbit_fast hidden_tile_pin
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_alarm x --high x
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_alarm x
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_alarm
~~~

## A pulse count operates on a second register

Suppose the actual incoming trace is Q repeated 2k + b times, followed
by the low marker. A [fourteen-cell plate](../../../Rule30/BobbinLogicTailPrimeEpoch.lean)
replaces each pair of pulses by a single 24-tick cycle. At tick 7
the next two cells contain any chosen seed u, in low-bit-first order.
Each cycle increments that pair modulo four, so at tick 7 + 24k
the physical pair contains z = u + k modulo four.

The terminating bit b now changes the action on the same pair.
Write L and H for the low and high bits of z. Nine ticks later the
pair is (¬L, H XOR (L AND ¬b)). After eleven ticks the update is
as follows.

| Input b | New value | z = 0 | z = 1 | z = 2 | z = 3 |
| --- | --- | --- | --- | --- | --- |
| 0 | z + 1 mod 4 | 1 | 2 | 3 | 0 |
| 1 | 2 − z mod 4 | 2 | 1 | 0 | 3 |

The [register proof](../../../Rule30/BobbinLogicTailPrimeEpochPair.lean)
allows all seeds and counts. A separate diagnostic theorem establishes
the same gate law if the two cells are overwritten at contact. The
[ordinary-row theorem](../../../Rule30/BobbinLogicTailPrimeEpochBoard.lean)
uses a single initial site per weighted input and no interventions.
After a common setup time the two sample sites at each tick t are
t − cut − 14 and t − cut − 15. The [AVX replay](bobbin_logic_return_tail_prime_epoch.py)
samples all possible contacts on that row before using the input sum
to check the result.

The 24-tick clock is `200202000202120121212220`. The terminal marker
first differs from it at offset 7 for b = 0 and offset 19 for b = 1.
A second variant, Quarter, takes Q repeated 4k + r times followed by
Prime marker 0. Its ten cells pass k complete 48-tick cycles and give
four distinct endings. The [uniqueness proof](../../../Rule30/BobbinLogicTailPrimeEpochDecode.lean)
shows that the quotient and remainder are unambiguous even with an
arbitrary continuation. These two clocks differ from Q. The pair
cycles autonomously until release and the terminal instruction acts
once. Running another round would require a compatible downstream
clock and a way to relaunch the count. The snapshot time here depends
on k, so this result alone gives no all-time stationary alarm.

~~~sh
make orbit_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch
~~~

### One orbit with registers of unbounded size

The [infinite version](../../../Rule30/BobbinLogicTailPrimeEpochInfinite.lean)
uses one row. On the east it has the phase-four, period-20 source. On
the west, in increasing ray order, it has the 14 bits of 6248, then
six zeros, then `101001` repeated forever. At tick 7 the register
starting on ray 14 is entirely zero. At ticks 7 + 24j it stores epoch
j. For every p = 16, 32, 64, … some fixed width m ≤ 48p gives the
same first m cells exactly when two epochs agree modulo p. The width
bound is linear in the number of states. The proof uses the advance
of the outermost high and the fact that adding a cell leaves the
period unchanged or doubles it.

The [first four rays](../../../Rule30/BobbinLogicTailPrimeEpochInfiniteGate.lean)
apply one fixed nonlinear update on every visit.

~~~text
A' = NOT A
B' = B XOR A
C' = NOT C
D' = D XOR NAND(A, B XOR C)
~~~

With a finite pulse train the [first terminal](../../../Rule30/BobbinLogicTailPrimeEpochFirst.lean)
can be identified by testing the two short trit words every tick at the
moving exit. Eight ticks after its start, a single raw site selects the
low bit. The [other register cells](../../../Rule30/BobbinLogicTailPrimeEpochMemoryRun.lean)
retain the quotient. This gives a growing family of physically distinct
states and a fixed update. Arbitrary instructions on those large
registers and a transition back to Q for another count remain open.

### A growing cycle of suffix operations

On any one nonempty patch between blank tails the
[cycle construction](PrimeCycle.md) supplies $N$ pairwise
noncommuting suffix operations for every $N=2,4,8,\ldots$.
A single initial cell selects the opposite phase. A three-command
gate uses that literal phase bit and an independent raw input to
control a write. At the next higher digit a full lap produces the
complementary value, which can then control another write. Each
installed cycle still has a prescribed order.

### Selectable short programs and a generated interrupt

A [finite instruction library](PrimeProgram.md) gives all binary
four- and eight-command schedules from two noncommuting pairs, and
all 65,536 sixteen-slot hold or flip schedules on one data bit.
A separate weighted front can interrupt an alternating controller,
transfer a current quotient digit into the tag and use it in the
next operation without replacing the register.

### Arbitrary two-gate cascades

A [27-cell program](PrimeCascade.md) issues any two-input Boolean
write on an independent operand, then any three-input Boolean write
using that result and the incremented address. All 4,096 pairs work
on four literal input cells. At every program return the gates act
on the current operands. Program 994 at address 1 feeds both outputs
back intact after 128 beats.

### A generated high digit controls a later operation

The [indexed release](PrimeIndexed.md) turns the weighted score into a
two-bit address and an independently masked carry. Every higher
digit can also select a signed AND on two literal cells. The same
initial row repeats this operation with possibly different signs for
a guaranteed interval. The receiver and source sizes are linear in
the number of represented states for a fixed source formula.

### A computed result enters a western register

The [western receiver](PrimeWest.md) inserts a generated formula
result at one end of a prescribed half-line. It can execute any
finite list of the sixteen two-register gates, or load that result
into an arbitrarily high digit of a period-28 protected register.
Two loaded lower digits can update it four ticks later.

### A computed selector moves the register

The [address selector](PrimeFork.md) uses a period-36 western carrier.
A formula bit selects protected addresses 121 and 1706 or 115 and
6185, with the lowest digit fixed at 9. It also writes any binary
gate of the formula value and an independent operand at the selected
second digit. Either choice retains unboundedly many protected
digits. A separate 78-cell patch implements a literal multiplexer.

[Arbitrary finite instruction lists](PrimeScript.md) now change the
selector. Each 168-tick packet updates the live selector, issues
a binary gate at the chosen address, and uses the resulting digit
to control a neighbor. The selector feeds the next packet. The
permanent hierarchy resumes after the final packet.
