# A count and its own arrival pulse meet

The [odometer](CARRIER29_METER.md) gives raw count digits at the first changed trit. The changed trit also acts on those digits. It launches a four-cell packet that travels west and changes a stored result at a distance.

## A physical XOR with the 64-unit digit

Use level 6 and an input with `64k` ones. As always, each supplied bit is an independent 715-site field. A pad based on length and level aligns the clock. One extra cell holds a chosen bit `b`. Here are accelerated replay commands for zero and 64 ones, with the same initial payload.

```sh
python -m research.general.lamp_stop.carrier29_packet "$(printf '%064d' 0)" 6
python -m research.general.lamp_stop.carrier29_packet "$(printf '1%.0s' {1..64})" 6
```

At arrival, the target bit still equals `b` in both cases. Eleven ticks later the target is `b XOR (k mod 2)`. At arrival plus one tick a generated zero carries the command. Flip only that zero to one and the target becomes `!b` for every k. The normal computation uses no edits. This single-cell test isolates the role of the travelling command.

With length 64 and payload zero the following outcomes are on the same ray. Their physical sites differ because arrival times differ.

| Ones | Arrival tick | Digit | Target site at arrival + 11 | Normal target | After command edit |
|---:|---:|---:|---:|---:|---:|
| 0 | 801790 | 0 | −372965 | 0 | 1 |
| 64 | 803646 | 1 | −371109 | 1 | 1 |

## How the pulse travels

Write ray `n` for the final port and `j` for the tap offset. At arrival the register in increasing ray order begins with one, zeros up to the tap, then digit `q` and current target `c`. The first trit forces the one at ray `n` to zero. After one more tick, `a011` sits at rays `n+1` through `n+4`. Normally `a=1`. Editing the generated zero makes `a=0`.

While the interval is blank, each tick replaces `a011` with `(!a)011` two rays farther west. This is a speed of one physical site west per tick. The arbitrary eastern history cannot catch the packet. At the far end, the local interaction is exact.

* For `j = 6 + 2m`, at age `m + 5` the target at offset `j+1` is `c XOR (m even) XOR (a AND !q)`.
* For `j = 5 + 2m`, at age `m + 4` the tap itself is `q XOR (m odd) XOR a`.

These laws work at arbitrary distance. They apply to each tap with sufficiently many zeros to its east, in particular digit i when the count is divisible by `2^i`. A target's current value `c` can already depend on earlier evolution. For digit 6 the offset is 18 and the Lean proof shows `c=b` for all k. This extra check matters. For digit 3, offset 12, the current value already contains the digit and the ordinary write cancels it.

The computation is on a moving register. The replay uses the known pulse date to sample the target. A later autonomous branch, a repeated pass, and a stationary detector would be additional results.

* [Arbitrary-distance packet](../../../Rule30/LampStopCarrier29MeterPacket.lean), [two-tick launch](../../../Rule30/LampStopCarrier29MeterShot.lean), [odd and even contacts](../../../Rule30/LampStopCarrier29MeterBranch.lean)
* [Exact 64-unit XOR](../../../Rule30/LampStopCarrier29MeterSixtyFour.lean), [replay](carrier29_packet.py), [tests](../../../tests/python/general/test_lamp_stop_carrier29_packet.py)
