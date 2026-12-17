# A generated Bobbin residue controls a later write

[Shuttle](../../../Rule30/TagRelayApexShuttle.lean) performs one
[Bobbin FIFO](../../forward_loom_bobbin/fifo/README.md) pop per 541959 Rule 30 ticks.
The source rules are `(10000, 00100, 01000, 0, 00110)`. Each FIFO
digit records the absolute position of a pending one modulo five.
The write phase q is the absolute tail position modulo five.

A single periodic sequence of nine western commands serves all admitted
inputs. No command depends on a pop result or on any diagnostic edit.
Five raw sites 0, 1, 5, 16, 20 at each return recover the entire FIFO
and q with the known command index. A separate bit at x = 42512,
440031 ticks into each visit, selects the live operation in the
writable states. It is read directly from the running orbit.

## Exact scope

[Source](../../../Rule30/TagRelayApexShuttleSource.lean) admits every raw word whose
**initial** scan has one of the following fourteen values. For example,
the first group contains XX, XY, YX, YY, WX, WY and PW for
X = 01000, Y = 00100, W = 00001, P = 10000.

| q | Ordered one positions modulo five |
| --- | --- |
| 0 | 11, 12, 21, 22, 41, 42, 04 |
| 1 | 22 |
| 2 | 3 |
| 3 | empty |
| 4 | 311, 312, 321, 322 |

An input may contain arbitrarily long zero runs. The compiler scans
the word for its ones. It executes no source instructions. The physical
steps skip zeros, so one visit counts one high source digit, with an
absorbing return once no ones remain. At every source prefix through
first exhaustion, `Shuttle.trace` gives exactly the corresponding write
phase and pending residues, indexed by the number of highs consumed.

[The reduction](../../../Rule30/TagRelayApexShuttleFIFO.lean) proves for arbitrary
FIFO states that eventual disappearance of all ones agrees with Bobbin
generation exhaustion. [The physical theorem](../../../Rule30/TagRelayApexShuttleSource.lean)
`Shuttle.realization` supplies one common pair of periodic exteriors on the
admitted inputs. A fixed literal detector on sites −149961 through +28
fires at precisely the return times with no ones left. It thus eventually
fires iff the ordinary cyclic-tag queue empties. An earlier zero-only
tail can remain in that queue when the physical detector first fires.

[The dictionary](../../../Rule30/TagRelayApexShuttleCode.lean) covers 92 combinations
of command index and FIFO over 35 states. Every residue is used, but at
most three pending ones are stored. This restriction leaves the unbounded
FIFO problem open.

## An append controlled by a generated digit

Start with WX. W writes two digits, 2 and 3, behind the surviving 1.
After one more pop that generated 2 is at the head and the queue is 232.
[The comparison](../../../Rule30/TagRelayApexShuttleCausal.lean) changes just the
low sample at x = 42512, tick 1523949 to a high on that very row.

| Visit | Ordinary WX | Edited WX |
| --- | --- | --- |
| 0 | q0, 41 | q0, 41 |
| 1 | q0, 123 | q0, 123 |
| 2 | q0, 232 | q0, 232 |
| 3 | q0, 321 | q0, 322 |
| 4 | q1, 21 | q1, 22 |

The unedited 2 writes a 1. The changed pin selects the 1 instruction
and writes a 2. Both keep the older 32. After the following pop the
ordinary run reaches q1 with 21 and the edited run has q1 with 22.
The [first run](../../../Rule30/TagRelayApexShuttleBranch.lean) fires at visit 10
and every visit thereafter. The edited run keeps popping and rewriting
the two 2s forever, with no detector hit at any tick.

[The XX orbit](../../../Rule30/TagRelayApexShuttleLoop.lean) never fires and
renews its two records every four pops. At any visit 36k, changing the
generated X control from high to low selects the same WX expansion.
The first hit follows 4979559 ticks later. Raising the newly generated
2 control 1083918 ticks after that first change prevents all hits.
For k > 0 the first control is itself the return of a written digit.

[Independent writes](../../../Rule30/TagRelayApexShuttlePair.lean) also work for
every X/Y pair. Allow arbitrary consecutive pin replacements away
from visits divisible by nine. After each two decisions the pair consists
of exactly those two delivered bits, coded low = X and high = Y.
Each bit returns inverted at the pin two visits later, even under
intervening replacements. Neither external replacements nor timed
reads are part of the ordinary simulation or its detector.

## Replay

    python -m research tag_relay_apex_shuttle
    python -m research tag_relay_apex_shuttle --flip 2
    python -m research tag_relay_apex_shuttle 0100001000 --flip 0 2
    python -m unittest discover -s tests -p test_tag_relay_apex_shuttle.py

Each of the three runs was checked on a single 2167836-tick Rule 30 cone.
The samples before edits were 0100, 0101 and 1101. The delivered samples
were 0100, 0111 and 0111. Both edited trajectories reached q1 with 22.
The fast tests check the complete finite dictionary, raw source prefixes,
successive writes and delayed interventions. Set `APEX_SHUTTLE_FULL=1`
to add all three long cones.
