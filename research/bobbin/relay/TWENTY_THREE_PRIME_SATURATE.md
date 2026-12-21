# A generated score drives any one of 8,192 decisions

Choose thirteen bits in the program. A weighted formula score S,
plus any number of compact count inputs, selects bit min(S,12)
on an ordinary Rule 30 orbit. The selected bit controls the next
signed computation. Its nonnegative result can enter a fresh table.
For example, the first table can select one of two signed sums and
the next table can ask whether the selected sum lies in {2,5,6,9,11}.

The twelve low scores are individually distinguishable. All scores
from twelve onwards share the last entry. The tables are static
program data. Every operand appears in the starting configuration
as an uncomplemented literal. Control times and sites are fixed
across all assignments and all choices of the table bits.

This improves the [reusable zero test](TWENTY_THREE_PRIME_CASCADE.md)
and complements the [terminal threshold](TWENTY_THREE_PRIME_CUTOFF.md),
which reaches larger cutoffs. The new detector consumes the old
score and hands on a single control. All the tables are installed
in advance. The cost grows geometrically with their number. The
fixed periodic stock continues the computation but never calls
another table. The observations below use external coordinates
and provide no intrinsic halt test.

## A reset that can load a number

The [six-position trigger](../logic_return/Prime.md) has a stronger
behavior than needed for its original task. It preserves every count
up to twelve and clips all larger inputs to twelve. Its carry reports
zero. Two open-prefix certificates cover the extra cases. After the
entrance adapter the active field sees either twelve pulses then
marker 0, or thirteen pulses and any continuation. Both force twelve
pulses and the same low output register after the exit adapter.

Use the following passive words. The register is b and a high bit
has numeric value one.

| Word | Rays | Pulses gained | Result |
|---|---:|---:|---|
| `30010000` | 152 | 8 + b | b |
| `0030000` | 132 | 7 + b | Low |
| `4010000` | 152 | 8 | b |

Apply the trigger, then r copies of the first word and one debit
word. Budget 8r + 8 pulses for the passive part. When the old count
is zero the extra r + 1 pulses pay for the debit and leave r. Every
positive count instead loses one after clipping. The complete jump
takes 402 + 96r ticks and 582 + 152r rays. Its action is

```
Jᵣ(0) = r
Jᵣ(i) = min(i,12) − 1    for i > 0.
```

## Compiling a table

First XOR every entry with the entry at zero. Compile the twelve
remaining entries backwards. At the empty suffix, input zero gives
zero and input one gives one. Keep the nearest input h₀ and h₁
giving each bit. To prepend b, install J with parameter hᵦ. Now
hᵦ becomes zero and the opposite index increases by one. All
positive inputs move to the preceding slot. Prepend the normalized
zero last, using h₀. This step also sends every input above twelve
to the slot for twelve.

For a suffix of length k, the sum of its jump parameters plus h₀
and h₁ equals k + 1. Thus thirteen jumps need at most thirteen
copies of the first passive word **in total**. Apply the trigger once
more to obtain the complementary marker and use the third word to
fill unused slots. Every table occupies 9,992 rays and takes 6,780
ticks before shielding. The compiler uses the same layout for all
input scores, including scores far above the cap.

## Three twenty-ray tiles correct one period

The preparation uses a [shield](../../general/complexity/SHIELD.md)
after the full table. A new, shorter shield works after any fixed
duration field with the same history interface. In increasing ray
order use 3k copies of `00010101110100011111` and then four copies
of `00010100011111`. The whole shield occupies 60k + 56 rays.

During reverse preparation the incoming 12k symbols may be completely
arbitrary. The first three long tiles constrain the following prefixes.

| Long tiles traversed | Reverse history prefix |
|---:|---|
| 1 | `02210` or `02221` |
| 2 | `0221022100`, `0221022102` or `0221022120` |
| 3 | `022102212002` |

The last line is a reversed clock period. It leaves the long tile in
its original state. This lets the next three tiles correct the next
period, and induction handles any k. Lean verifies the first two rows
using 243 parallel cases for the next five symbols. The final step
needs only the next two symbols.

In forward execution each long tile gains one pulse. After the
first, the low register travels as `2002020001220` and the high
register stays `200212200020`. The four short tiles restore the low
register and gain three more pulses on either branch. Waiting for
all 3k + 3 new pulses to pass leaves the original count and control
in front of the literal continuation. The next preparation therefore
begins with 4k + 3 complete periods.

## Issuing the next instruction

Measure time in twelve-tick periods. Let N be the incoming boundary
and J the fee of the [weighted and compact header](TWENTY_THREE_PRIME_CASCADE.md).
The 180-ray adapter `040400` handles either control label and adds
ten pulses. One [shield](../../general/complexity/SHIELD.md) covers
the entire table. A 336-ray exit restores the polarity of entry zero,
equalizes the latency and releases the live control on the standard
[arithmetic interface](TWENTY_THREE_PRIME_MOTION.md).

```
A = 4(J + 575) + 23
R = N + 45,064 + 60J
t = 12A − 2
z = t − R
control tick = t + 9
control site = z − 1
```

The next block contains m independently programmed arithmetic
operations. Each uses the previous control and a raw literal to
choose a signed change in {−1,0,1} and a new control. Intermediate
sums can be negative. Only the endpoint entering a table must be
nonnegative. Both final control labels are accepted.

```
N′ = R + 5,850m + 240
J′ = A + 334m + 14
A′ = 4A + 2,379 + 1,336m
R′ = R + 46,144 + 60A + 25,890m
```

The final table can instead start any finite arithmetic sequence and
the periodic growth operation. With an empty final sequence, the
count rises by one on each visit when the result is low and stays at
zero when high. The exteriors have fixed periods 5,850 and one.

## Physical replay

```sh
make orbit_fast preload_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_saturate
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_saturate --count-inputs 1100 --bit x 1 --table 0010011001010 x,1211,0011 --table 0100000000000 --flip 0
RULE30_PRIME_SATURATE=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_saturate
```

In the second example the first score is two. At tick 30,427 the
cell at −18,791 is high, inhibiting the increment at x. The second
score is zero, so the control at tick 166,267 and site −107,085 is
low. A separate replay that reverses the first control at its time
of use yields second score one and a high second control. The
AVX-512 natural orbit and AVX2 intervention both checked the incoming
scores, all twenty-six jump counts, the markers inside and after both shields,
the independent operation and the periodic growth records.

## Lean proofs

For the faster shield, use
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFast`
in namespace `Field.Shield.Fast`. The modules `Parallel`, `Cases`,
`Edge` and `Wash` prove the reverse correction in `twelve` and `clean`.
The modules `Panel` and `Wall` supply the forward `repair` and the
general preparation theorem `install`.

Use the module prefix
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturate`
and namespace `SixPulse.Command.Saturate`.

| Modules | Main results |
|---|---|
| `Parts`, `Clamp`, `Charge`, `Jump` | `clamp`, `charge_ok`, `move` cover every natural input and arbitrary prepared suffix. |
| `Table`, `Run`, `Lookup` | `Table.lookup`, `Table.budget`, `route`, `test` compile the static predicate and verify the physical result. |
| `Gate`, `Install`, `Issue` | `equalize`, `shield`, `ready` fix the polarity and transmit the result to a fresh computation. |
| `Step`, `Series`, `Patch`, `Input` | `Instruction.walk`, `Instruction.growth`, `follow`, `Reader.budget` cover the whole finite program. |
| `Board`, `Orbit`, `Force` | `Reader.projection`, `west`, `pin`, `read`, `observe`, `report`, `intervention` give literal inputs, fixed exteriors and the physical outputs on the original and diagnostic orbits. |
