# Alarm track handoff

The completed work is in [the Duet note](../../../research/general/lamp_stop/CARRIER29_RIM_DUET.md).
The Lean kernel verified the physical zero alarm and continuing pair
arithmetic. The optional native suite passed all five tests, including
four detector runs through tick 1,129,082 and its neighbors.

## Pending 199-ray bridge

This is a search result. There is no kernel proof yet. The same live
pair high used by Duet.Sensor.experiment can instead steer a new paired
bank count while leaving the first countdown running on its original rays.

Use the eight-tick contact of Sensor.state false, encoded as 136+3·256.
The prehistory to the west is 12201212. At age eight start a 199-ray
plate equal to carrier29_pair.field("01111",25) in west-to-east order.
The low ray comes first in qportword, the reversed string.

The four trit streams in qto.in are the marker C with no intervention,
idle with bit 10 flipped, idle with no intervention and C with bit 10
flipped. All flips are at age eight. The input trits to the eleven-ray
register are saved in qregps in order idle, A, B, C. The A and B
variants are saved separately in qextras with and without edits.

Each of the main four streams gives the same first 148 trits at the
western exit, Rearm.carrier 26 148. Then the first two give Pair.flag
false, the last two Pair.flag true. The saved qport0 through qport3
contain the open-input certificate candidates in reverse chunk order.
For each file reverse the lines, discard the final line, subtract two
from each chunk width and use the remaining strings as Pick.digits.
Check Field.Pair.Prime.parts with the input stream, the 148-trit carrier
followed by the intended flag, those chunks, width 199 and the value
of qportword read least-significant bit first. Model the proof after
LampStopCarrier29RimQuarterThreshold.lean and its receiver. Convert
the flag into the new count with Return.runBank via Return.body.

The code 16r+1 with d=false always gives lag 4r, e=true. Repeat each
new bank command eight times to realize 16 times the new tally plus
one via Return.code. The original count still runs while the new one
starts. Earlier stages expire, and no persistent random access,
unbounded self-replenishment or universality follows from the bridge.

Case A on the 199-ray plate fails the timing test. For wider coverage,
qto6-results.txt gives a separate unverified candidate labeled 0011:0 with
phase 12, word 001011101111 and 391 ticks. That search included both
cases of A in addition to the four main streams.

## Reproduce the saved data

From the repository root, verify the fixture files, then work inside
this directory. The C++ files are standalone scratch searches.
back58.cpp and xproof.cpp supply helpers via renamed main functions.

```sh
python -m wip.finish-dec21.alarm.check_fixture
cd wip/finish-dec21/alarm
g++ -O3 -march=native -std=c++20 qto.cpp -o /tmp/duet-qto
/tmp/duet-qto 12 32 22 <qto.in
g++ -O3 -march=native -std=c++20 qproof.cpp -o /tmp/duet-qproof
cat qportword qto.in qextras | /tmp/duet-qproof 14
g++ -O3 -march=native -std=c++20 qto6.cpp -o /tmp/duet-six
(cat qto.in && awk '{print $1,$2}' qextras) | /tmp/duet-six 14 34 24
```
