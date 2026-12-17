# Detecting even the completely erased packet

[Guardian](../guardian/README.md) presents a specific problem for
a single-site detector. If both ones of an emitted `0110` are cleared,
the standard detector at −884 cannot tell this from an ordinary quiet
visit. A second site, **−871**, distinguishes them nine Rule 30 steps
after the intervention. The detector needs only the two raw columns,
including for an unbounded sequence of total erasures.

## What the station reads

The clears, if any, occur at offset 2066 after the ordinary step has
generated the packet. Here are the three observations after the edit.
Every one of them is taken strictly later, at a separate site from
the cleared cells −876 and −875.

| Physical outcome | −871 at 2075 | −884 at 2104 | −884 at 2115 |
| --- | ---: | ---: | ---: |
| ordinary launch, including label 6 | 1 | 1 | 0 |
| flag passes as `0110` | 0 | 1 | 1 |
| first one cleared to give `0010` | 1 | 0 | 0 |
| both ones cleared to give `0000` | 0 | 1 | 0 |

The first two samples detect a genuine transmission if either is low.
The third distinguishes a completely erased flag from an intact one.
Both disturbed sites are in the past light cone of the extra sample.
The packet is absent after a full clear, but its surrounding wave is
still different from an ordinary launch. This experiment recovers the
fact of transmission and the kind of fault. It does not protect against
arbitrary changes to that surrounding wave.

[Rescue.wire](../../../Rule30/TagRelayApexRescue.lean) verifies the additional
site for all 16 initial register values, including ordinary phase six.
The proof allows arbitrary eastern data and any aligned Apex installation
distance at least 148. It uses the certified six-bit right boundary for
phases five and six, and stock lane control for the rest.

## Finding the start from the raw columns

The observer slides the same check over **every tick**. It requires
highs at the following offsets on the primary site −884.

```
0  19  424  515  617  1017  1418  1819  2219
2526  2925  3316  3712  4106
```

The first five synchronize a launch. The high at zero eliminates
extra matches on the disturbed column that the four [Eye](../../hidden_tile/holly_apex_eye/README.md)
probes alone would admit. The later probes close the gap near the next
return, where any false start would require a high inside a guaranteed
blank interval. [Rescue.aligned](../../../Rule30/TagRelayApexRescueClock.lean)
allows extending the final five probes to any required count `m` by
using the long beacon's high positions, each shifted by 2109.

For direct commands with up to 15 extra spins, `m = 5` always works.
This gives 16 samples for detection and 17 for classification.
A reported time is the start of a matching visit. Its last required
probe arrives 4106 ticks later. The station has no access to the turn
times, input, label table or fault schedule.

## Physical control and recovery

[Feedback](../../../Rule30/TagRelayApexFeedback.lean) proves the return law for
an arbitrary fixed direct landing. A complete loss on label 5 produces
incoming label 6 at the receiver. The next physical state is the image
of that incoming label, so an erasure can change the next visit.
[Flight](../../../Rule30/TagRelayApexFeedbackFlight.lean) and [Receive](../../../Rule30/TagRelayApexFeedbackReceive.lean)
handle every trajectory of clears and the original station.
[Sustain](../../../Rule30/TagRelayApexSustain.lean) proves that if 5 and 6 have
the same image then the controller sequence is independent of all
faults. This includes Guardian.

[RescueSignal](../../../Rule30/TagRelayApexRescueSignal.lean) and
[RescueLoop](../../../Rule30/TagRelayApexRescueLoop.lean) prove exact detection
and classification in either case. All claims refer to the actual
controller trajectory, including when the input to the next decision
depends on the preceding physical loss.

For Guardian the [source theorem](../../../Rule30/TagRelayApexRescueGuardian.lean)
`Guardian.reliable` provides a single encoding for all four Siren seeds.
It quantifies the fault sequence after fixing this encoding. Reports
are exactly at `17122 n` when the actual compiled source after `4 n`
pops begins with a flag. For seed `1` these are all visits from 3
onward. With every packet completely erased, `Guardian.every_loss`
proves that the original one-site test stays silent forever and the
two-site test continues reporting. The pure growing flag train is
represented by its finite head quotient as in Guardian.

## Replay

```sh
lake build Rule30.TagRelayApexRescueGuardian
python3 -m research tag_relay_apex_rescue 1 --steps 6 --blank 0 1 2 3 --nick 4
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_rescue.py'
```

This example has three harmless attempts on ordinary visits. The
next three reports are a total erasure at tick 51366, a first-one
clear at 68488 and an intact delivery at 85610. The replay actually
clears each requested site, samples both columns on every tick, then
checks the results against the source. The tests include all sixteen
physical phases under an attempted complete clear.
