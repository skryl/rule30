# Two generated controls on one physical timeline

The short version of the result is that a channel can be enabled
early and a payload can be selected later. Both choices affect the
same output on a single ordinary Rule 30 run.

The physical sites are independent of the inputs. The western half-line
from site zero is common to every run and repeats every 268 cells. The
finite eastern patch is prepared by inverse scans. No inverse scan is
needed to observe either control or the eventual output.

## Read the two controls

The operands are positive front count I and nonnegative rear count J.
Times below are ordinary forward ticks, with rightward sites positive.

| Tick | Site | Raw value |
| --- | --- | --- |
| 0 | 1 | High |
| 1 | 2 | High exactly for J = 1 |
| 2 | 2 | Enable, high exactly for J ≠ 1 |
| 555 | 5648 | High |
| 556 | 5649 | High exactly for J = 0 |
| 557 | 5649 and 5648 | Clear, both high exactly for J = 0 |

Starting at q = 0, sample a single bit at tick 182 + 15q and site
−85 + 15q. The **first low** is the output. Samples after the first
low have no promised meaning.

| Rear | Enabled | Clear | First low at q |
| --- | --- | --- | --- |
| J = 0 | Yes | Yes | 265 |
| J = 1 | No | No | 0 |
| J ≥ 2 | Yes | No | I + 265 |

A disabled channel gives its answer at tick 182, before the late
decision. On an enabled channel the first possible low is at tick
4157. This leaves time for the tick-557 write to affect it.

The natural output recurs indefinitely. Add 180r to every sample
tick and subtract 88r from every sample site, for any r ≥ 0. The
same first-low rule gives exactly the same answer.

## Causal check

The formal intervention test starts a copy of the ordinary run and
assigns one enable bit at tick 2 and the two clear bits at tick 557.
All other cells at both ticks are left as they were. Each setting
has an exact prediction on the original sample line.

| Enable, clear | First low |
| --- | --- |
| 00 | 0 |
| 01 | 0 |
| 10 | I + 265 |
| 11 | 265 |

For example, run `python -m research.bobbin.relay.bobbin_relay_rail_twin_twice`.
The default command checks three ordinary rows. Their natural
results are 265, 0 and 640. On the last row the four trials produce
0, 0, 640 and 265. The assignments are diagnostic interventions only.
The ordinary rows evolve without edits.

## Construction

The [opposed endpoint work](TWIN_OPPOSED.md) supplies a 174-cell
plate which clears the front when the rear is empty. An 898-cell
adapter then adds 40 front pulses. On positive J it restores the
countdown's nine-trit marker with J+14 rear pulses. On zero J it
instead supplies 15 pulses and an 11-trit prefix of the next one.
That difference keeps an original zero distinguishable from one.

After 15 inverse countdown rounds the front is 265 + I for positive
J and 265 otherwise. The rear is now at its marker for J = 1 only.
Preparing a 5092-cell section with a fixed 555 inverse sweeps puts
that comparison at the physical enable port. The 174-cell plate
appears later in direct time. The calculation used to construct
the row therefore visits the two gates in the reverse of their
physical order.

There is a useful exact invariant behind the intervention result.
If the early channel is enabled, then by tick 557 the **entire**
row in the moving frame agrees with the row used to verify the
174-cell plate. Changing the late pair on that row chooses between
two outgoing lengths. The first 33 sampled pulses cannot see that
change. The rest of the calculation consists of the late gate,
the adapter and 16 countdown records, contributing 232 further
pulses. Together they account for the common offset of 265.

For a uniform family of inputs choose any N and any independent
0 ≤ i,j ≤ N. The two-stage reference parameters and resulting
values are

```
a = 0, b = 1
k = 30i + 50j
m = 23(N−i) + 41(N−j)
trim = 1920N + 10 − 81j
I = 12096N + 67 + 303i
J = j
```

There is no conditional test of j in those expressions. The trim
does depend on j. Preparing the finite eastern patch can spread
changes to many bits. This proves independently selectable counts
and interaction of two generated controls. A scalable construction
for arbitrarily many data-dependent operations, common infinite
program stock and a fixed halting detector remains open.

## Verification

The Lean modules have prefix
`Rule30/BobbinRelayRailTwinStageRaceOpposedTwice`.

| Module suffix | Statements |
| --- | --- |
| `Load`, `Pulse` | Shifted comparison, both local gate actions |
| `Enable`, `After` | Whole-row restoration, two-setting causal test |
| `Physical`, `Controls` | Raw sites, arbitrary diagnostic settings and all recurring copies |
| `Family` | Independent consecutive inputs and common periodic stock |

The Python replay uses the accelerated `orbit_fast` runner when built.
Run `python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twin_twice.py'`
for the ordinary, intervention, repeating-output and reference checks.
