# A two-counter halt bit read with two external probes

Every CM2 program has an exact **scheduled** one-cell halt test on an
unmodified Rule 30 orbit. Each instruction begins at a port. Follow the
same moving path to its first low. Read one cell 780 ticks later and 340
sites to the west. This bit is high exactly when the instruction pointer
has left the program. Nothing is written to the automaton.

**The program table and the scheduling probes are external.** The [fixed interpreter](#one-table-and-period-for-all-programs)
now places the varying source program in the input. Even with this change
the two probes can separate without bound. Their meeting chooses the point from
which a new count is read. This proves an equivalence for that observation
procedure. It leaves autonomous Rule 30 universality open.

[The moving boundary test](TWIN_GATED_BUNDLE_CHAIN_EDGE.md) now
shows that this very reader gives the same answers, even with the
fixed interpreter, on a plain half-line of ones whose endpoint
waits or moves west according to a periodic clock.

## What the proof gives

* [Relay.trace](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowResult.lean)
  gives a unique scheduled position for every source step, including
  stuttering after halt. The moved row is a valid register machine in
  the same format. The first low on the unary output gives a code
  that uniquely determines both registers and the current bounded label.
* [Relay.exact](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSignal.lean)
  proves that the scheduled test eventually succeeds if and only if
  the original CM2 program terminates. [CM2](../../../Rule30/TwoCM.lean)
  uses the convention of Dudenhefner, FSCD 2022, Definition 2.
  [Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16) is the external
  undecidability result for the source.
* [Relay.opposite and noUniform](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowLimit.lean)
  exhibit two programs with opposite halting behavior on **the very same
  initial row**. Consequently no predicate of the orbit alone works on
  all these direct program encodings. The proof concerns this compiler.
  It leaves other encodings and a single fixed interpreter open.

## What makes the timing matter?

For the examples below the initial counters and label are all zero.
Both programs have three instructions. A conditional decrement jumps
when the register was positive and falls through when it was zero.

| Label | Program A | Program B |
|---:|---|---|
| 0 | Increment X | Decrement X, jump to 4 on success |
| 1 | Increment X | Increment X |
| 2 | Increment X | Decrement X, jump to 0 on success |

A falls off the end. B returns to its starting state after three steps.
The divider seed for both programs uses d = 24 and input 5. The **only**
difference is the finite table of probe motions. Different later visits
pick up different values from the shared space-time diagram.

## One arithmetic operation

The [periodic divider](TWIN_GATED_BUNDLE_CHAIN_FLOW.md) starts with
input i and a rear clock at zero. Record the first-low index r and
the lag z to the first high. The low occurs at i + ceil(i/d). The lag
is the least nonnegative residue of −i modulo d. Write q = floor(i/d)
and c = ceil(i/d). Then r+z = (d+1)c.

[The affine return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowAffine.lean)
turns this into a new register in exactly the same physical format.
Choose any two natural numbers a and b. The next position follows
these record and pulse counts.

```
s = (a+1)(r+z) + (d+1)(b+1)
k = r + 1 + a [z > 0]
```

There are (a+1)c + b + 1 whole clock periods. Each supplies one unit.
Moving forward k pulses leaves i + (a+1)c + b + 1 − k = **aq+b**.
The rear returns to zero. The unconsumed infinite program is intact.
The [earlier repeated divider](TWIN_GATED_BUNDLE_CHAIN_DIGITS.md)
uses a = 1 and b = 0.

## Replacing a numerical count with a meeting

Use the following displacement from any port. K = 14850 + 1140d
and W = 21796 + 1687d.

```
S(s,k) = (Ks+15k ticks, (K−W)s+15k sites)
```

A reference probe visits S((a+1)m+d+1,m+1) for m = 0,1,…. It starts
with one fixed move and then repeats the same stride. A reading probe
takes the first-low path and the bounded lag scan. From there the
[fixed offset for z](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSensor.lean)
takes it to S(r+d+1,r+1). It then repeats stride S(1,0).

At phase-matched contact both record and pulse coordinates must
agree. The pulse count forces m = r. The record count forces the
reading probe to have taken ar strides. These are the
[only matching indices](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowPaths.lean).
The algorithm can wait for contact without storing r numerically.
The [final move](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowContact.lean)
is S((a+1)z+(d+1)b, a [z>0]). Every leg fits within unit propagation
speed. A trajectory here specifies observation points. No particle
in the Rule 30 field is known to implement the reference probe.

[The separation bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSeparation.lean)
uses coordinates (time, time minus displacement). If a marker phase
is within B on both axes of the trigger, then 15r ≤ (2K+17)B.
For any fixed B, some inputs put every marker phase farther away.
The displacement between phases is fixed for a given instruction.
This bound is specific to these paths.

## One table entry per instruction

[Two trips](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRelay.lean)
suffice. For the first, use a = d. As soon as z is known use b = i mod d.
This restores the input unchanged, with the residue available to select
the next probe motion. On the second trip take the selected a and b.
The [induction](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRoute.lean)
uses only raw samples, the fixed table and the contact rule. No update
changes the physical row. At a halt the table simply preserves the number.

For m instructions take M = m+1 and d = 6M. For current label j and
registers X,Y put N = 2^X 3^Y. The [numeric encoding](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowCode.lean)
is MN+j+1 on a live instruction and dN for every missing label.
Divisibility by d is now equivalent to halt, while the quotient at halt
still gives N. The original [remainder compiler](../../../Rule30/TwoResidueRun.lean)
uses the low digit of N in base six to detect either zero register.
The [adapted table](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowCompile.lean)
shifts each live label by one and scales a transition to a missing label
so its result is a multiple of d.

The finite divider data depend on the encoded starting state. The west
has period (21796+1687d)(d+1), the same for all programs of a given
length. The east is blank. Programs of different sizes can require
different periods. The table is consulted by the observer at every step.

## One table and period for all programs

[Relay.Fixed.correct](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFixed.lean)
uses the existing [719-label interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean).
A single integer x carries the program, both initial counters and
the initial instruction pointer. [Reserve](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowReserve.lean)
redirects every terminal label to one extra label. This yields a
constant d = 4320. The western period has 31,584,937,156 cells. The
east is blank. Only the finite data vary.

There is now a single observation predicate on rows for every CM2
instance. Its finite table never changes. If two encoded rows are
identical, the two source runs have the same halting behavior. The
counterexample above still applies to the direct compiler.

This fixed version is a symbolic result. Its encoding is enormous.
The probe contacts still choose the next interpretation of the row.
A local autonomous controller would have to implement their effect
or avoid them entirely.

## Independent checks

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFixed
make orbit_fast
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_probes
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_probes 2 2
```

The [simulator](bobbin_relay_rail_twin_gated_bundle_chain_probes.py)
offers two modes. `live` asks for one raw cell at a time using the
original row. `replay` uses predicted windows for speed, checks them all
on one forward light cone and feeds the resulting bits back through the
contact reader. Its predictions are a diagnostic only.

For the small two-entry table mapping 2q to q and 2q+1 to q+2,
AVX-512 verified the following visits. The high at the first
instruction here means divisibility. This example uses a general
arithmetic table, so that high has no halting interpretation.

| Instruction | Tick | Site | Register | First low tick | Digit |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 408 | 2 | 51435 | 0 |
| 1 | 359850 | −168312 | 1 | 394140 | 1 |
| 2 | 873885 | −409377 | 2 | | |

A separate AVX-512 run used the empty CM2 program and two zero
registers. The encoded number 6 triggered at tick 151935 and the halt
cell was high at tick 152715. Both trips returned the same number,
the second at tick 2429520. The tests also compare the compiled
arithmetic to direct CM2 execution on a finite grid of inputs. These
checks do not replace the unbounded Lean argument.
