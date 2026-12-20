# Two ways to address the same literal and opcode table

The [table](JUMP.md) stores independently chosen bits and unary
instructions. Every entry has a raw data cell and four nearby
opcode cells in the initial row. The following sources both deliver
an address to that table by physical timing.

## A generated register controls the address

Start with three Boolean inputs A, B, C. Rule 30 computes A OR B,
then AND with C, then complements that result to initialize a raw
register. Each source instruction consists of a count flag and a
unary operation. With the count flag enabled the current bit adds
+1 to the signed total S for a one and −1 for a zero. A disabled
flag adds nothing. The instruction then updates the bit. For N
instructions the selected address is

```
J = 17 + 317N − S
```

This is a formula for the effect of the installed source instructions.
The installer never computes S or J. Each enabled instruction widens
into 73 count contributions with the same bit, for a 2482-tick effect
in either direction. A final balancing section depends only on N.
The first stationary report is at tick 500 + 9966J and begins with
the literal at address J. Its attached instruction acts on this exact
cell at the next register step.

For a diagnostic let the source program be U followed by V. Change
one live register cell after U. The prefix keeps its contribution.
V now contributes its total starting from the changed bit, redirecting
the table read. All later instructions, cells of the table and initial
tails are unchanged.

| Run for A=0, B=0, C=1 with one enabled hold | Ordinary | Diagnostic |
| --- | --- | --- |
| Site 1105420 at tick 1909 | 1 | 1, then flipped |
| Next register sample | 1 at tick 675407 | 0 at tick 680371 |
| Address | 333 | 335 |
| Stationary sample tick | 3319178 | 3339110 |
| Literal and operation | 1, invert | 0, write one |
| Result | 0 | 1 |

[Encoding](../../../Rule30/GridRevisitPhaseDelayCharge.lean),
[ordinary orbit](../../../Rule30/GridRevisitPhaseDelayChargeInput.lean),
[source timing](../../../Rule30/GridRevisitPhaseDelayChargeClock.lean)
and [single-cell intervention](../../../Rule30/GridRevisitPhaseDelayChargeTurn.lean)
are verified in Lean. The ordinary theorem rules out every earlier
marker. The intervention theorem gives the redirected raw cells
and operations at their new dates.

## A single probe fetches an enabled entry

Number slots from zero. F supplies requests and G supplies stored
enables. F and G have disjoint physical input masks. A slot launches
when both are one. The earliest such slot k selects literal k and
operation k. If there is no match, neither stationary marker ever
occurs. On the two-tick prepared board, every request bit is one
literal cell at site 16370 + 28470k. Setting one of these to one in
an otherwise unrequested board selects address k. The table,
enables and all other cells stay fixed.

A [converter](../../../Rule30/HiddenFollowPairBridge.lean) translates
the arriving period-17 pulse to a period-34 command. Spacing launch
slots by 73 gives one pair of matching inputs a 24820-tick delay per
logical address. A short common header aligns the crossing. The
physical address is 5 + 10k, so every tenth table entry stores a
logical entry. The first marker on the prepared board appears at
tick 50328 + 99660k. Subsequent logical entries follow every 74840
ticks on the moving register.

[Pulse alignment](../../../Rule30/GridRevisitPhaseDelayPair.lean),
[disjoint inputs and one-cell probe](../../../Rule30/GridRevisitPhaseDelayProbe.lean)
and [readout](../../../Rule30/GridRevisitPhaseDelayRead.lean) are
verified in Lean.

These two constructions use independent sources. The signed-register
construction always produces a read for a finite program. The enable
test with infinite silence belongs to the probe construction.
Neither construction writes back to the table or executes a loop
that repeatedly generates new addresses.

## AVX replay

With `orbit_fast` built, run from the repository root. The first pair
reproduces the two rows of results above. The ordinary replay scans
for premature reports at every tick with `--continuous`. The default
replay checks candidate dates and all register cells used by the
timing formula.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_charge 0 0 1 H 1 --entry 333 1N --entry 335 01 --continuous
python -m research.general.grid_revisit.grid_revisit_phase_delay_charge 0 0 1 H 1 --entry 333 1N --entry 335 01 --flip 0
```

With enables `1011`, requesting slot 2 gave the literal and result
pairs `11`, `01` starting at tick 249648 on AVX-512. Requesting slot
1 on the same board gave no report within the simulation horizon.
The Lean theorem covers all future ticks in this case.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_read 0000 1011 1010 H01N --request 2 --count 2
python -m research.general.grid_revisit.grid_revisit_phase_delay_read 0000 1011 1010 H01N --request 1
python -m unittest tests/python/general/test_grid_revisit_phase_delay*.py
```

## Delaying the request

The entire dormant prepared board advances by 34 places to the
right every 34 ticks. This includes the probe slots and the
independent table, even for nonperiodic inputs. A probe initially
at site P is therefore at site P + 24820m after 24820m ticks.

Take the all-low request board. After this wait, raise the single
moving request pin k. The enable still comes from G[k]. If enabled,
the fixed station now receives the literal and instruction from
entry **k + m**. The first marker arrives at absolute tick
50328 + 99660(k + m). If disabled, no marker ever appears. The
proof uses the same two markers at every stationary location
−175 − 2482n. Each location gets its own first marker, 7484 ticks
after the previous location.

There is also a finite family with both ports fixed. To offer
choices 0 through N, encode enable i in slot 34(N − i) and
table entry i in slot 34N + 5i. The single request location is
16370 + 967980N. Choose i by waiting 967980i ticks there. The
moving slot then under that site is 34(N − i), and the delay adds
39i to its lookup index. Every answer uses the original station.

These timing experiments include one explicit intervention after
an idle wait. An autonomous source for this later request remains
open. The ordinary disjoint-input query above needs no intervention.

[Station array](../../../Rule30/GridRevisitPhaseDelayArray.lean),
[periodic transport](../../../Rule30/GridRevisitPhaseDelayOrbit.lean),
[request timing](../../../Rule30/GridRevisitPhaseDelayRequest.lean)
and [two fixed ports](../../../Rule30/GridRevisitPhaseDelayPort.lean)
give the proofs. The following AVX replay raised moving pin 0 after
49640 ticks and read entry 2 at the fixed detector at tick 249648.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_read 0 1 101 HN1 --request 0 --wait 2
```

## The passing pulse inverts earlier request bits

On the same ordinary run that fetches entry k, the pulse passes
request slots k−1 through 0 in reverse order. At each one the
*original moving pin* changes value relative to its dormant phase.
For slot i < k, let T = 24820(k − i) and P = 16370 + 28470i + T.
These are ticks and physical sites on the prepared board.
The cell at P at tick T contains the complement of F[i]. A dormant
pin would have repeated its original value after this many ticks.
At tick T+1 both immediate neighbors of P hold F[i] again.

The AVX-512 replay with F = 01101 and G = 10011 gives the following
windows centered on P. All four writes occur in one run.

| Slot | Tick T | Site P | Initial bit | Five cells at T | Three cells at T+1 |
| --- | ---: | ---: | --- | --- | --- |
| 3 | 24820 | 126600 | 0 | 10101 | 010 |
| 2 | 49640 | 122950 | 1 | 10001 | 101 |
| 1 | 74460 | 119300 | 1 | 10001 | 101 |
| 0 | 99280 | 115650 | 0 | 10101 | 010 |

Flipping just the middle cell after the tick T observation flips
all three following cells. If G[i] = 0, this edit gives exactly the
same **entire infinite row** as changing F[i] at setup and waiting
until T. In this case either value of F[i] keeps the same successful
lookup address. This gives an arbitrarily long single sweep of
independently stored bits. A second pass that uses the rewritten
bits to choose a new address remains open.

[Local crossing](../../../Rule30/GridRevisitPhaseDelayTouch.lean),
[the sweep](../../../Rule30/GridRevisitPhaseDelaySweep.lean)
and [whole-row edit equivalence](../../../Rule30/GridRevisitPhaseDelaySweepEdit.lean)
give the Lean proofs. The second command includes a diagnostic edit.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_sweep 01101 10011
python -m research.general.grid_revisit.grid_revisit_phase_delay_sweep 01101 10011 --flip 2
```

## The request also counts an independent prefix

Three inputs share a new tape. F supplies requests and G supplies
enables as before. W is a third bit at every location. The first
jointly high request k selects an entry based on how many earlier
W bits were high.

```
J = 5 + 31k + number of ones in W[0:k]
```

The pulse visits those weights on its way to the table. A single
428-ray section relays the same incoming signal in 357 or 374
ticks. The slower route uses 350 rays followed by an ordinary
78-ray block. Both clock at period 17 before arrival. The Lean
proofs cover all 197 permitted incoming pulse prefixes with every
possible continuation.

Each weight uses two copies of its section. The double section
and a dormant 390-ray request pair take 1054 ticks for W = 0 or
1088 ticks for W = 1. Repeating each weight 73 times, with a request
only at the start, gives 31 or 32 units of 2482 ticks. These are
exactly the table's address units. The selected slot launches from
the request pair at its western edge, so its own weight is excluded.

The entire setup has the same periodic tails for all finite inputs
and finite table contents. Two ticks after installation the request
for k occupies a single cell at site 16370 + 90958k. On this prepared
board, site −175 first reports the selected literal at tick
498 + 9966J. The attached instruction acts on it 3742 ticks later.
No match means both markers remain absent forever.

| W | Request | Selected address | First marker tick | Literal | Operation | Result |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| 00 | 1 | 36 | 359274 | 1 | invert | 0 |
| 10 | 1 | 37 | 369240 | 0 | write one | 1 |

These two AVX-512 runs change only the weight track. Both use the
same request, enables, table and tails. The simulator finds the
first raw marker at the fixed site. The installer computes neither
the prefix count nor J.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_rate 00 01 00 --request 1 --entry 36 1N --entry 37 01
python -m research.general.grid_revisit.grid_revisit_phase_delay_rate 00 01 10 --request 1 --entry 36 1N --entry 37 01
```

The [crossing checker](../../../Rule30/GridRevisitPhaseDelayRate.lean),
[fast section](../../../Rule30/GridRevisitPhaseDelayRateFast.lean),
[slow section](../../../Rule30/GridRevisitPhaseDelayRateSlow.lean),
[composition](../../../Rule30/GridRevisitPhaseDelayRateSlot.lean),
[lookup](../../../Rule30/GridRevisitPhaseDelayRateLookup.lean) and
[single-cell request](../../../Rule30/GridRevisitPhaseDelayRateProbe.lean)
give the proofs. The launch condition depends only on F and G.
The weights can redirect the read but cannot suppress a successful
launch. Each run traverses one prefix. Writing a new weight and
consulting it in a later pass remains open.

[Prefix parity](RANK.md) uses the same two-speed slots to start a
recurring physical choice between two marker positions. Its first
stationary bit depends on all payloads before the match.
