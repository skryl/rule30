# A repeated eastern input on ordinary Rule 30

The [Toll station](../station_coupled/README.md) has an alternative
receiver. On the resulting ordinary Rule 30 orbit the fixed station
reads a cell at site 220 every slot, restores the entire western
program, and uses the value on its next launch. Every cell evolves
by Rule 30 throughout. The same western program works with **any**
initial eastern tail.

The received values are determined by the orbit. Getting the correct
return stream for the universal program remains open. The reduction
below spells out the required return using two fixed sites, the
finite preload, and no source configuration tests.

## How one bit enters

Keep the Toll turn length P = 69,537 and use the original protected
return on closed turns. On open turns a [card](../../../Rule30/PentaTollEyeCard.lean)
sends phase q by choosing launch state 0 or 4 respectively. Both are
silent. The travel lane still has depth 5,752. The change is in the
western preparation of a 312-cell face. The timing is relative to
the start of an open turn.

| Tick | Leftmost site | Event |
| ---: | ---: | --- |
| 10,270 | −4,740 | Departure |
| 69,106 | −146 | The face is in place |
| 69,193 | −59 | A protected 279-cell prefix ends at 219 |
| 69,193 | 220 | The single new bit b |
| 69,342 | 90 | One of four 24-bit messages |
| 69,537 | 0 | Standard eight-cell packet with b at 4 and q at 5 |

[Before](../../../Rule30/PentaTollEyeBefore.lean) and
[After](../../../Rule30/PentaTollEyeAfter.lean) certify the two prefixes
and the four continuations by kernel reduction. They track the
possible five-bit extensions of a guaranteed prefix and check
that the two low columns in the moving frame follow one common
236-step clock. The western stock can therefore be installed
independently of both q and b. [Entry](../../../Rule30/PentaTollEyeEntry.lean)
uses command 212580 and fourteen copies of 140453 to normalize the
messages.

| q | b | Message, lowest site at low bit | Packet address |
| ---: | ---: | --- | ---: |
| 0 | 0 | 0x7cd507 | 0 |
| 0 | 1 | 0x8c19a7 | 2 |
| 1 | 0 | 0xef4d82 | 1 |
| 1 | 1 | 0xffe252 | 3 |

[Card.alternate](../../../Rule30/PentaTollEyeCausal.lean) proves a causal
test for every admitted open turn. At the pickup tick keep every
cell below 220 fixed and allow an arbitrary replacement from 220
onwards. After another 344 ordinary steps the packet holds the
replacement bit at 220 and the original phase. Every negative
site is restored exactly. [Driver.response](../../../Rule30/PentaTollEyeResponse.lean)
specializes this intervention to every positive slot on every
station orbit. This test is separate from the unedited operation.

## A fixed western program

[Eye.Ready.advance](../../../Rule30/PentaTollEyeRun.lean) works for
arbitrary sequences of valid open and closed turns. Repeating
sequences have a [finite western encoding](../../../Rule30/PentaTollEyePeriod.lean).
The proof of its period uses one trajectory. The installation
works independently of the pickups on that trajectory.

For the universal [station](../../../Rule30/PentaTollEyeProgram.lean),
write R for the fixed label period and D = 20R. One logical
slot has D turns, with an open final turn. The western program
repeats after DR turns. The initial packet and all sites to its
west are fixed. [Eye.input](../../../Rule30/PentaTollEyeInput.lean) allows
any finite word starting at site 8 and any fixed periodic right
background. The following laws hold on all these orbits, even
without a correct return. Write X(t,i) for the raw cell.

* At tick PDj the pair is q(j) = X(PDj,5), b(j) = X(PDj,4).
  Both begin low. For j positive, b(j) = X(PDj−344,220).
* The next phase is q(j) XOR (b(j) AND control(j)). The fixed
  station emits at X(P(Dj+h)+8,−1) the value b(j) AND
  test(j,h,q(j)) for each h from 0 through D−1.
* The 18,447-cell plate at −23,669, the 18,080-tick word at
  −5,590 and its 39 taps agree at every start tick. Their exact
  starts are PDj + 11,235 where alert(j), b(j) and NOT q(j)
  all hold. The detectors themselves need no clock.

The [register and alarm laws](../../../Rule30/PentaTollEyeSource.lean)
and [echo law](../../../Rule30/PentaTollEyeStock.lean) use only the western
installation and the initial packet. The alarm proof excludes
false starts throughout the new admission interval as well.

## What remains to obtain universality

Use the [same finite preload](../station_coupled/README.md) L
as the fixed-line station. The condition [Eye.Return](../../../Rule30/PentaTollEyeUniversal.lean)
is the following equality on a single unedited orbit, for every
positive j.

    X(PDj−344,220) = L(j) OR (j ≥ R AND X(P(j−R)+8,−1))

The guarded term is zero for j less than R. For every finite slot
prefix [Driver.through](../../../Rule30/PentaTollEyeRoute.lean) proves
that these equalities are equivalent to receiving exactly the
reference stream on that prefix. The equivalence extends to
infinite streams. [Eye.conditional](../../../Rule30/PentaTollEyeUniversal.lean)
then identifies both eventual firing and arbitrarily late firing
with two-counter termination. To turn this into a universality
proof for ordinary Rule 30 by this route, one would still need
an effective construction of initial eastern inputs satisfying
the return condition for arbitrary instances. Unrestricted
variation at one pickup tick does not supply such a construction.

## Independent raw replay

```sh
lake build Rule30.PentaTollEyeInput
make orbit_fast preload_fast
python3 -B -m research penta_toll_eye 0 0 --count 2
python3 -B -m unittest discover -s tests -p test_penta_toll_eye.py -v
```

The [replay](penta_toll_eye.py) alternates an open XOR phase
update with a closed identity report. It samples the raw spatial
plate at each launch, checks the face and the intermediate messages,
and scans all complete windows on the detector column for both
temporal alarms. There are no orbit edits. The initial packet
encodes q and a low operand. In the otherwise blank east only
site 15 varies, with value e.

| q | e | Two phases sent | Two pickups | Alarm starts |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | 00 | 01 | 219846 |
| 0 | 1 | 01 | 11 | 80772 |
| 1 | 0 | 10 | 11 | 219846 |
| 1 | 1 | 11 | 01 | none |

Thus for this finite test the first pickup equals q XOR e,
the next launch phase recovers e, and the second pickup is
always high. These four runs exercise all four reception branches
on one western program. The table covers only the four turns
replayed, with no claim of perpetual feedback for these inputs.
