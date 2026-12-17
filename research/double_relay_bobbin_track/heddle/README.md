# Eleven ticks from a raw input back to a working gate

A stationary Rule 30 controller has one register at site 2. It runs six
Boolean gates in eleven ticks. The last operation writes the result of
an XOR into the first NOR of the next round. The strict west returns
exactly. **Every cell from site 2 eastward is free at the entrance.**

Watch site 2 on every tick. Whenever the recent samples end in `110`
or `10001000`, take the next sample as the result. Continue sliding by
one tick. This announces every generated result, with no false readings
or required clock. Even a single edit of the live register at any return
keeps every announcement on time.

## Constant western control

At sites j below −3 put bit (99+j) mod 143 of the
[Flare](../../compass_queue/flare/README.md) pattern
`0x85ade5a420fa313a3bdf23c1cdcca43cbe7`, least significant bit first.
Sites −3 through 1 are `10001` in increasing order. This entire half-line
returns every eleven ticks, for every eastern continuation. In particular
no program needs to be placed to its west.

Write A for the current register and U for the bit physically present
at site 3 at each operation. A gate updates A on the following tick.
The register moves only between two neighboring cells.

| Offset | Register site | Operation | Destination |
| --- | --- | --- | --- |
| 0 and 1 | 2 | NOR of A and U | 2 |
| 2, 4 and 6 | 2 | NOT A | 1 |
| 3, 5 and 7 | 1 | NAND of A and U | 2 |
| 8 | 2 | Copy A | 1 |
| 9 | 1 | Copy A | 1 |
| 10 | 1 | XOR of A and U | 2 |

With Uj denoting site 3 at offset j, the next result is given by

```text
(((A OR U0) AND NOT U1) OR NOT U3 OR NOT U5 OR NOT U7) XOR U10.
```

The six Uj are generated on the orbit. They can be correlated. No
claim of arbitrary independent control of each read is needed.

At any result tick T = 11, 22, 33, …, change **only site 2**.
Whatever the continuation, the next bit at site 3 reverses. When
site 3 at T is low the first NOR result at site 2 reverses at T+1.
When it is high the second NOR result reverses at T+2. In either case
the controller remains ready and the detector continues across the edit.

## Two linked registered gates

Place a 23-bit word at sites 2 through 24, low bit first. Start with
the base shown below and set the three indicated sites independently
to a, b and c. All higher sites remain arbitrary.

| Mode | Base | Sites of a, b, c | Site 2 at 11, z | Site 2 at 22 |
| --- | --- | --- | --- | --- |
| 0 | `0x20c` | 6, 7, 10 | NOR(a,b) | z OR NOT c |
| 1 | `0x121` | 4, 5, 6 | a OR b | z OR NOT c |
| 2 | `0x645` | 5, 7, 10 | a OR b | z OR c |
| 3 | `0x472` | 2, 4, 11 | a equals b | z OR NOT c |
| 4 | `0x1cb2` | 2, 4, 10 | a equals b | z OR c |
| 5 | `0x224` | 2, 5, 8 | a OR NOT b | z OR NOT c |
| 6 | `0x424` | 2, 5, 11 | a OR NOT b | z OR c |

In **every** row of the table, replacing just the generated bit z
at tick 11 by u changes the expression at 22 to the same function of
u and c. This holds for both possible u and all original inputs.
For example, mode 0 with a,b,c = 0,0,1 gives consecutive results 1,1.
Clearing site 2 at 11 gives 0,0 on the same uninterrupted readout.

The table covers the first two registered operations. The general
gate law and the observer continue for all time. A method for feeding
an arbitrary succession of independent operands from a running
cyclic tag computation is still missing.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Heddle`.

* [Ready.returning](../../../Rule30/DoubleRelayBobbinTrackHeddle.lean) checks
  eleven masks for sites 0 through 5. The transition admits either
  eastern extension bit at every tick.
* [Ready.loop and Ready.consume](../../../Rule30/DoubleRelayBobbinTrackHeddleLoop.lean)
  link the operations. [Ready.feedback](../../../Rule30/DoubleRelayBobbinTrackHeddleEdit.lean)
  checks a live intervention after any number of rounds.
* [Read.Legal.join](../../../Rule30/DoubleRelayBobbinTrackHeddleRead.lean)
  uses overlapping three-sample constraints to protect the detector
  across arbitrary whole-round joins. [Ready.readout and Ready.edited](../../../Rule30/DoubleRelayBobbinTrackHeddleSplice.lean)
  cover the two marker lengths from the first available sample.
* [Link.literal, linked and controlled](../../../Rule30/DoubleRelayBobbinTrackHeddleLink.lean)
  verify the seven circuits, including the single-cell dependence at 11.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleLink Rule30.DoubleRelayBobbinTrackHeddleSplice
python3 -m research double_relay_bobbin_track_heddle 001 --check
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle.py
```

The replay evolves one exact light cone and independently checks
the returned west, each gate and the observed dates. The tests also
compare against scalar Rule 30, regenerate all masks, exercise all
56 circuit settings with two eastern tails, and inject a single
change at each of 45 successive returns on three distinct orbits.
