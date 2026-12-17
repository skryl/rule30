# Runnel composes arbitrarily many Bobbin reductions

Choose a common depth d before choosing two independent operands
i and j. Install the two raw words U(d+2i) and U(d+2j) in alternating
groups. The fixed Rule 30 alarm occurs exactly when the binary
[Bobbin source](../../forward_loom_bobbin/depth/README.md) on the two words
eventually empties. This happens iff i = j. Every unequal pair
stays silent forever. A single stationary register runs the
whole comparison.

The same orbit also recovers **all d intermediate generations**
on equal inputs. Each generation has a physical intervention
test. For every r with 1 ≤ r < d the fifth generated residue
at layer r has an identifiable transition at site 7. Raising that
one cell at its second boundary erases the transition and prevents
the alarm forever. No edits are required on ordinary runs.

## What the register computes

Use 0 for the five-cell block P = 10000 and 3 for B = 00010.
The depth family uses the substitution

    H(0) = 0
    H(3) = 333033
    U(n) = H^n(3333).

One Bobbin sweep of H(w) at write position zero produces w in
the one-position FIFO. Starting with the two input words,
generation r therefore has the two words U(d+2i−r) and
U(d+2j−r) for 0 ≤ r ≤ d. This is a statement about actual
appends of the binary tag system. See `sourceLayer`.

Runnel handles the substitution by an eight-state cycle. Write
q = 4 x(6) + 2 x(4) + x(7) for its current position. Its eight
live Holly phases in order are 3, 0, 2, 8, 4, 7, 1 and 5. Phase
6 is a separate veto. The initial phase is always 3.

| Raw digit | Effect on q |
| --- | --- |
| 3 | Add one modulo eight |
| 0 | Add four modulo eight |

The six digits 333033 advance by nine steps, exactly one modulo
eight. Thus H(3) acts like 3 on **every** incoming phase.
H(0) already acts like 0. The identity persists through arbitrary
nesting. One raw interval for H^r(b) has the same physical action
as the command for b. At its endpoints x(7) changes precisely for
a three. The veto phase stays fixed under either digit.

The register uses a summary of each interval. The two transitions
commute. It does not execute a separate second chronological
pass through a FIFO. The intervals for successive reductions
nest in the same run. Recovering all intermediate words by
reading transitions is an external decoding operation. The physical
comparison, veto, release and alarm operate without this decoder.

## Installation

Each raw group begins at the next unread digit of one operand.
A zero occupies just one digit. A three starts a group of

    W(d) = (5^(d+1) − 1)/4

digits. This is the length of H^d(3). Encode the group's digits
literally in order, then pad with idle commands to W(d). The
grouping exposes the input alignment. Every 3 uses one fixed
command on either side, and likewise for every 0. There are no
commands carrying the lower words or the outcome of a comparison.

Use one left group, store, one right group, judge. Repeat for
n groups, release and then probe forever. The left operand
determines n in `board`. It is the group count, or equivalently
the length of U(2i). A missing group defaults to a single zero
with padding. Unused right groups can be dropped. Distinct U words
disagree before either word ends by the [Plait](../plait/README.md)
prefix argument. Thus a common bound chosen for both operands
also works whenever it covers the shorter group sequence.
`depth` covers this case. The installer never tests equality.

The command stream is encoded together in the initial western
Rule 30 field. Its far west is periodic by `exterior`. The two
operand encoders are independent at the command level. Disjoint
physical input patches and recognition of an unaligned concatenation
are outside this result.

## Stationary contacts and alarm

Let T = 73,722 ticks and W = W(d). Count pairs k from zero.
Times in the table are relative to T (2W+2) k. A live pair
includes the first mismatch.

| Time | Sites on the physical orbit |
| --- | --- |
| T W | Site 7 is the left reduced bit. |
| T (W+1) | Site 6 stores the left bit. |
| T (2W+1) | Site 7 is the right bit and site 6 records equality. |
| T (2W+2) | The phase returns to 3 on equality or latches veto phase 6. |

`Loaded.reads` proves these contacts. `Loaded.layerAt` identifies
the earlier reductions on every live pair. `Loaded.allLayers`
recovers both complete one-position FIFOs for equal inputs.

The release time is D = T ((2W+2) n + 1). At D + T k, sites 4
through 7 read 0110 precisely on success. The sensor at −869 has
period T after release. A successful comparison removes exactly
one high at D + T k + 1438 relative to the veto reference with the
same commands. The fixed 4,580-cell spatial marker starting at
−4964 and the 4,096-tick marker at −869 both start at

    D + T k + 952    for k ≥ 0.

`every` proves the exact occurrence law for all ordinary ticks.
`exact` equates eventual spatial detection to eventual binary
source exhaustion. The physical delay is determined by the
scan length. It does not predict the exact emptying time of the
tag run. For unequal inputs neither marker ever appears.

| d | i = j | Pairs | First alarm |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 4 | 1,254,226 |
| 1 | 0 | 4 | 4,203,106 |
| 2 | 0 | 4 | 18,947,506 |
| 2 | 1 | 124 | 585,132,466 |
| 3 | 0 | 4 | 92,669,506 |

## Interventions inside the first group

For any r < d the layer-r FIFO starts with 333033. Its fifth
entry corresponds to the first left interval from T (3 W(r)+1)
to T (4 W(r)+1). Site 7 goes from one to zero. Raising the final
zero alone makes the transition disappear. It changes phase 3
to phase 0, one step farther on the eight-cycle. Every remaining
raw digit preserves the discrepancy. The left bit at the store
changes, the right bit remains high and the judge vetoes the run.
`deep` proves permanent rejection, including detector windows
that overlap the intervention. Layer zero concerns the original
input. All positive r concern actual generated entries.

| r | Site 7 high | Site 7 low, intervention tick |
| ---: | ---: | ---: |
| 0 | 294,888 | 368,610 |
| 1 | 1,400,718 | 1,843,050 |
| 2 | 6,929,868 | 9,215,250 |

## Reproduction

The six-opcode commands use the [Spindle Circuit](../spindle_circuit/README.md)
stationary compiler. Idle, release and probe are Plait's blank,
release and probe.

| Command | Opcodes |
| --- | --- |
| 3 | 8 3 1 1 3 1 |
| 0 | 20 20 4 25 1 25 |
| store | 1 2 2 6 2 2 |
| judge | 13 3 2 6 26 4 |

```sh
python -m unittest discover -s tests -p test_forward_loom_runnel.py
python -m research forward_loom_runnel 2 0 0
python -m research forward_loom_runnel 2 0 1
python -m research forward_loom_runnel 2 0 0 --edit 1
python -m research forward_loom_runnel 0 0 0 --raw
python -m research forward_loom_runnel 1 0 0 --one
python -m research forward_loom_runnel 1 0 0 --one --edit 0
```

The default checks compare decoded physical transitions to literal
binary Bobbin sweeps. The raw replay uses the native light cone
backend. The two one-pair checks release early after 1,032,108
ticks of comparison plus the release command. The clean prefix
rings at 1,106,782 and the edited prefix stays quiet through
the probe. The complete depth-zero replay runs for 1,326,996
ticks. Import `Rule30.ForwardLoomRunnelHeartbeat` for the Lean
proofs at unrestricted depth and time.
