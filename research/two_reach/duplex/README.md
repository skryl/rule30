# A live branch and a stationary record

Import `Rule30.TwoReachEastGate`. All theorem names below are in
`Rule30.Two.Reach.East`.

## One physical switch

Take the dense five-state controller of the
[first-HALT construction](../dwell/README.md). In front of each
program command f(k), insert ten copies of an independently supplied
data bit a(k). Both possible ten-command words are identities on all
five packet states. This gives the original program on the complete
packet every 429 physical ticks, with 198 sites of westward motion.
`Duplex.data_wire` and `Duplex.program_wire` give the two raw inputs
at separate times and places.

At the boundary of a completed two-counter stage, state 0 means the
machine has halted within its tested steps. State 4 means it has not.
Reverse the very first copy of the next data bit, leaving the other
nine copies and every other command alone. After the ten commands,
the two ordinary and switched rows carry the following states.

| Tested halt | Data bit | Ordinary | Switched |
| --- | --- | --- | --- |
| no | 0 | 4 | 4 |
| no | 1 | 4 | 4 |
| yes | 0 | 0 | 2 |
| yes | 1 | 0 | 3 |

The unread program is identical. It immediately runs on this new
state. The packet trajectories differ at **every** subsequent
command boundary exactly when that test answered yes. All later
operations are permutations. `Duplex.branch`, `Duplex.follow` and
`Duplex.persistent` give the closed handoff and its persistence.
`Test.bounded` specializes the distinction to an arbitrary original
step bound. `Test.right` provides two further one-site readings at
the end of the intervention.

There are two equivalent ways to make this choice. Change one
command of the preloaded stream, or flip the physical cell at
−198k−1 after 429k ticks. `Switch.physical` proves equality of the
entire rows at that instant. The initial tapes can differ at many
positions. At the decision time their unread tails are identical
by the slot wire law, and the right side agrees by the light cone.
The ordinary and switched packet claims concern the eight packet
cells. Even when the controller trajectories agree, the east wake
still carries the intervention.

A test is also readable without making any change. `Gate.source`
gives all 16 Boolean functions of the actual halt answer and the
independent data bit. Truth-table index 2h+a uses the halt answer
h and data a. A requested function selects one raw site and tick
during the first slot. Each site is between +7 and +10 in the moving
frame. For example, table 9 tests equality at tick 39 and offset −8
from the slot's starting origin, which is +10 in the new frame.
The nine remaining copies restore the original state.

## An independent physical record

For the unexpanded dense stream, take the command launched at tick
39j and site −18j−1. Its rightmost signal after any given delay d
is its command bit XOR a function of strictly earlier commands and
the initial packet. The transport and its inverse work causally for
any sequence of delays. `Column.fixed` reads the complete infinite
command history at site zero and times 57j+1. `Column.stationary`
computes the inverse, prescribing this sampled column online.

On the expanded stream, sampling that same column at the full rate
recovers both inputs. Keeping only the samples at 627j+1 suffices
for the data alone when prior program bits are known.
`Duplex.stationary` proves this lower-rate version. Another choice
of delay aligns the output with the packet at the end of every
429-tick block, at moving offset +626. `Duplex.fixed_site` and
`Duplex.aligned` let the caller prescribe an arbitrary raw output
stream alongside an independent program. The calibration uses
finite computations on earlier inputs. It may require infinitely
many nonzero initial data commands.

For eventually low raw inputs a and f, `quiet` and `finite` give
an exact finite patch with an effective cutoff when bounds on the
two input supports are given. `Test.supported` applies to the
resident two-counter machine and any finite raw data input.
The common program support bound is still existential. These are
sampled stationary readings, and the all-time alarm and effective
input questions for unbounded two-counter runs remain open.
The branch uses a live five-state result. The unbounded eastern
record has an external reader and does not feed that packet.

## Checks

Run `lake build Rule30.TwoReachEastGate` and
`python3 -m unittest discover -s tests -p test_two_reach_duplex.py`.
The tests regenerate 64 prefix certificates, compare ordinary,
physically reversed and preloaded streams on direct Rule 30 cones,
and exercise both stationary and aligned records. They test the
small blocks directly. The generic Lean proof supplies the link
to all original two-counter landmarks.
