# A stopping two-counter machine with a fixed detector

Watch **0011 at physical sites −2, −1, 0, 1**, continuously from
tick zero. A single Rule 30 encoding accepts arbitrary X,Y. For
the nine-label program below, the detector fires if and only if
the source machine halts. There are no hits before the halt or on
any nonhalting input, including the long waits between instructions.

| Initial Y | Source outcome | First 0011 |
|---|---|---|
| Odd | Halts after 2Y+1 instructions and 2Y+1 ticks | 26(X+Y+1) |
| Even | Repeats both transfers indefinitely | Never |

The precise limitation matters. **The detector is wired to a
control bit that already exists at installation.** That same bit
persists on a moving ray and selects the branch at Y-zero. The
stationary signal starts from its initial value. The separate
[downstream construction](../counter_wave/README.md) waits
for the final Y-zero marker to write the receiver, and proves
that removing the marker cancels the positive detection forever.
Both handle this particular program. General two-counter control
remains open.

## Ordinary instruction table

The source uses [Two.step](../../../Rule30/TwoMachine.lean) with one visit
for each instruction. Start at testY0 with the given registers.
The suffix 0 or 1 is a finite control label. The next INC happens
only after a successful decrement.

| Label | Instruction | Nonzero exit | Zero exit |
|---|---|---|---|
| testY0 | DECJZ Y | putX1 | testX0 |
| testY1 | DECJZ Y | putX0 | stop |
| putX0 | INC X, go to testY0 | | |
| putX1 | INC X, go to testY1 | | |
| testX0 | DECJZ X | putY1 | testY0 |
| testX1 | DECJZ X | putY0 | testY1 |
| putY0 | INC Y, go to testX0 | | |
| putY1 | INC Y, go to testX1 | | |
| stop | HALT | | |

The first Y transfer alternates the Y labels exactly Y times.
At an even exit, X contains the entire mass N=X+Y. The X transfer
changes its label N times. The following Y transfer changes its
label N more times and returns to the even exit. These two legs
repeat on one unedited orbit. The live total of this program is
bounded by its input mass. The separate [growth program](../counter/README.md)
has unbounded registers and no halt.

## Seed and timing

Use level zero of the [growth counter](../counter/README.md)
for N. Write P for the spacing, S and F for the start and final
ages, and r and a for the active and auxiliary rays. In the
untranslated coordinates of the reference pulse these are −D(i)
and −D(i+1).

1. Evolve the single 1 in moving coordinates to reference time
   2(Y+1)P + S + 2X. Keep rays a through 0. This arithmetic launch
   formula is the same on every input.
2. Put the retained suffix at physical site B=13(N+1), starting
   with ray a. Place 0000110 immediately below B, with periodic
   left exterior of period 143 and blank right exterior.
3. Continue ordinary Rule 30 with no edits. The time origin for
   the detector is installation.

The stationary shield is an existing generic result for arbitrary
data beyond a seven-bit prefix. See [the shield](../../../Rule30/CompassQueueFlareShield.lean)
and [its low-input pulse](../../../Rule30/CompassQueueFlareSend.lean). The
transfer only reads rays at or above a, so the entire live part is
preserved through the splice. The left period, in the order
indexed outwards from the patch, is bit (17−i) mod 143 of
`0x85ade5a420fa313a3bdf23c1cdcca43cbe7`.

The Y launches have coefficient 2(Y+1)+4j in units of P.
On a continuing run the X transfer follows a Y launch by one P
and the next Y transfer follows that X launch by three P. At the
first Y launch begin at age S+2X. All subsequent legs begin at S.
Each ordinary DECJZ or INC advances one physical tick. At age F
the marker supplies the literal zero bit at r+2. A live Y-zero
with high auxiliary starts the X transfer after P+S−F ticks.
An X-zero starts the Y transfer after 3P+S−F. A low auxiliary
at Y-zero chooses stop in one tick.

The higher of the two physical taps gives the direction. The next
value Rule 30 writes at that tap is the old bit XOR the zero flag.
At Y decisions, the lower tap contains 1 for even initial Y and 0
for odd initial Y. The current PC parity is the remaining Y parity
XOR the complement of that tap. In particular the same physical
ray initially wired to the shield selects the final live exit.

## Intervention

Flip just site B at installation. Both registers, the zero flags
and the direction writes through the first Y-zero are unchanged.
Every PC parity during that transfer is reversed. The live exit
and the stationary detector outcome both reverse. Lean proves
this complete first transfer and the detector outcome. The replay
also follows later transfers when the edited branch continues.

## Verification

```sh
lake build Rule30.CompassGrowthCounterStopEdit
python3 -m unittest discover -s tests -p test_compass_growth_counter_stop.py
python3 -m research compass_growth_counter_stop 2 3
python3 -m research compass_growth_counter_stop 2 3 --flip
python3 -m research compass_growth_counter_stop 2 2
```

For (2,3) the final transfer test occurs at tick 6. The source
halts at tick 7 and the first stationary word occurs at tick 156.
Editing only site 78 produces the opposite exit with the same
live (5,0) registers. The replay reads every detector tick on
the same orbit, independently of its instruction sampling.

All theorem names are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop`.

| Theorems | Claim |
|---|---|
| `encoded`, `retained`, `shared` | Periodic-tail input and permanently preserved moving rays |
| `instruction`, `loop`, `On.live` | Two-counter transitions, live decoding and observation delay |
| `first_halt`, `no_halt`, `final_test` | Exact first halt, infinite continuation and shared exit bit |
| `simulation`, `prepared`, `correct` | A [Two.Realizes](../../../Rule30/TwoMachine.lean) witness and initial relation for all X,Y |
| `signal`, `quiet`, `classification` | All-tick fixed-site correctness |
| `flipped`, `causal` | Same balances, opposite control and detector result |
