# Stationary transitions on sixteen packet values

A single Rule 30 installation can apply **any chosen function from 16
states to 16 states**, return its result to the original sites, and
release the next western instruction. Every input and every function
use the same return time. The command tape depends on the function
and the continuation. The state occupies the ordinary 27–38 cells at
the origin. All cells east of that packet are free.

This implements finite state updates. The command must already be
installed to the west. There is no demonstration that a generated
word of unbounded length becomes a new part of that command tape.

## How a command returns

1. The [Apex launch](../../../Rule30/TagRelayApexLaunch.lean) and
   [Cross receiver](../../../Rule30/TagRelayApexCross.lean) carry the sixteen
   values into sixteen Holly Four shells. One 1,518-cell receiver
   produces 38 certified cells on each branch. The
   [170-tick landing](../../../Rule30/TagRelayApexCrossLand.lean) takes those
   messages into Four packets using one leading pair 01, key 453069,
   and twelve spins. At distance parameter n the packet is at
   site n−1,229 at tick 3,581+10n.
2. A sequence of moving [Four instructions](../../../Rule30/TagRelaySixteenSwitchRun.lean)
   evaluates the desired table. Write t for its ticks and d for the
   distance it travels west.
3. [Lift](../../../Rule30/TagRelayApexLift.lean) changes the Four shell back
   into an Apex packet. It takes 443 ticks and moves 170 cells west.
   The western continuation is preserved exactly.

Taking n=1,399+d puts the last packet at site 0. The entire operation
takes **18,014+t+10d** ticks. [Bridge.send and Bridge.same](../../../Rule30/TagRelayApexBridge.lean)
prove the return and the exact input dependency. Appending any future
command requires only its own additional sites. All sixteen branches
receive the same continuation.

| Intermediate program | Return ticks | Distinct output states |
| --- | ---: | ---: |
| Empty | 18,014 | 16 |
| A | 20,103 | 16 |
| F | 20,103 | 15 |
| AACC | 26,612 | 16 |
| DDD and twelve spins | 26,612 | 16 |
| FACC | 26,612 | 15 |
| Full table | 541,678 | 1–16 |

The last three short programs are the synchronized commands
`Bridge.odd`, `Bridge.even`, and `Bridge.drop`. The drop merges
exactly input phases 1 and 7. In the direct
[Apex landing](../../../Rule30/TagRelayApexLand.lean), the other receiver uses
1,661 sites. Its 260-tick key sequence 506793, 70467, 234614, 5467
and thirteen Apex spins instead returns all messages directly to the
Apex alphabet. That shorter route does not need Four.

## Synthesis of the moving instructions

Each of A and F consumes 577 western sites in 409 ticks, moving 168
sites west. Neither needs a known cell to the east of the Four shell.
One rotation of the input phase takes 13 ticks and moves 6 sites west.

* A acts by (0 5)(1 14 10 13 7 12 6 8 9 2 4 3 11). Its thirteenth
  power exchanges only phases 0 and 5.
* F identifies 0 and 15. Repeating F followed by two spins six times
  changes 0 to 15 and fixes every other phase.
* C takes 440 ticks and shifts 177 sites. D takes 514 ticks and shifts
  206 sites. This gives the exact space and time identity AACC =
  DDD plus twelve spins, even though their actions are different.

The four bridges were found by keeping a common boundary pair at
every step and favoring words whose low bits distinguish the sixteen
cases early. [The checker](../../../Rule30/TagRelaySixteenMatrix.lean) propagates
a set of possible six-bit suffixes beyond a known interval. This allows
the proofs to assume only the ordinary input shell. Every boundary
pair and final word is checked for all sixteen inputs in
[the first chart](../../../Rule30/TagRelaySixteenSwitchChart.lean) and
[the second chart](../../../Rule30/TagRelaySixteenSwitchWideChart.lean).
[Direct.transmit](../../../Rule30/TagRelaySixteenSend.lean) uses these boundary
histories to restore any western continuation.

A meet-in-the-middle search found equal-duration programs for the
identity, one exchange of every cyclic distance, and one directed
merge of each nonzero offset. The [24 entries](../../../Rule30/TagRelaySixteenSwitchTable.lean)
each take 6,121 ticks and shift 2,544 sites. A total of 16 framing spins
moves both endpoints to any requested pair. A slot then takes 6,329
ticks and shifts 2,640 sites.

[Switch.compile](../../../Rule30/TagRelaySixteenSwitchCompile.lean) chooses the
first input for each output as its representative. A rank-r table
gets 16−r merges, each sending a nonrepresentative to its representative.
Then r exchanges put the representatives in their desired positions
without disturbing earlier assignments. Exactly sixteen slots suffice
for every rank. This gives a moving table at 101,264 ticks with
displacement −42,240. [Bridge.compile](../../../Rule30/TagRelayApexBridgeCompile.lean)
accounts for both alphabet changes and implements the supplied function
on the original Apex phases.

## Replay

The short tests read raw Rule 30 orbits. The optional larger tests
check all sixteen phases under each short stationary program and a
full noninjective table on input phase 9, including a chosen western
continuation.

```sh
lake build Rule30.TagRelayApexBridgeCompile
make orbit_fast preload_fast
python -m research tag_relay_apex_bridge drop 7
python -m research tag_relay_apex_bridge full 9
APEX_BRIDGE_FULL=1 python -m unittest discover -s tests -p 'test_tag_relay_apex_bridge.py'
APEX_BRIDGE_FULL=1 python -m unittest discover -s tests -p 'test_tag_relay_sixteen_switch.py'
```

[Moving replay](tag_relay_sixteen_switch.py) and
[stationary replay](tag_relay_apex_bridge.py) expose the two compilers.
The shared-block generator uses a fixed reference shell to compute the
western boundary history. It never takes the live input phase as an
argument. The stationary replay samples the actual receiver message,
all moving program handoffs, and the entire requested continuation.
