# A lossless test of three stored bits

A single Holly return can put **any Boolean function of the register**
at the physical pin while preserving all eight register values. Every
label stays available for another test. With a fixed program, only the
input packet changes across the eight runs.

For a sequence of tests `m[k]`, the sequence may be infinite. Start
with Holly label `i` in 0 through 7 and use bit `i` of each mask as the
desired result. In a single Rule 30 orbit, for every `k ≥ 0`,

* at tick `69537 k`, sites 4, 6 and 7 give the binary digits of `i`,
  most significant first,
* at tick `69537 k + 66987`, site 1184 gives bit `i` of `m[k]`,
* at tick `69537 (k+1)`, the full packet at the origin carries the
  same label, ready for the next test.

For example, testing masks `40 03 93 fe` in hexadecimal gives `0110`
on label 0 and `1001` on label 6. Both registers are intact afterwards.

## The contact

A turn uses the standard eastward trip, the seven landing commands,
and a payload of 792 commands. The following table gives the middle
18 commands of the payload. Issue ten spins (327684), then the two
listed opcodes, then six spins. Sample the first opcode after eleven
ticks. Weight counts the labels with a high sample.

| Weight | First | Second |
| ---: | ---: | ---: |
| 0 | 357870 | 328479 |
| 1 | 3079 | 304802 |
| 2 | 318486 | 141708 |
| 3 | 1032 | 5369 |
| 4 | 170 | 450871 |
| 5 | 334452 | 392253 |
| 6 | 107742 | 3899 |
| 7 | 2187 | 446369 |
| 8 | 2502 | 20840 |

For each weight we route the incoming labels through eight of the nine
traveling Holly phases. The two commands admit eight distinct output
phases even when seven inputs share the same displayed bit. A lead
of 585 commands arranges the labels, and 189 commands undo the
relabeling after the sample. Thirty sets of routing certificates suffice.
A single exchange before and after one of these covers all 256 masks.

## What can be observed

At site −850 the 15,601 readings from offsets 53,083 through 68,683
uniquely identify the entire current mask, independently of the stored
label. This stronger form of program distinction follows by transferring
the strip to hypothetical inputs and checking their pin values. Looking
only at the map between successive registers would always give the
identity.

For a selected mask `d`, the fixed [scope](../head_stream/README.md)
detector and its single-column version occur exactly at `69537 k + 965`
when the stored label is 4 and `m[k] = d`. The Lean statements quantify
over all candidate dates, including offsets between turns.

The test sequence comes from the initial western tape. The actual pin
depends on the packet in the live run. Lossless readout alone supplies
neither a conditional write after this particular contact nor storage
of a fourth independent bit.

## Verification

* [Raw](../../../Rule30/TagRelayLensRaw.lean) proves the command guards, pin
  values and preservation of eight distinct phases for each weight.
* [Route](../../../Rule30/TagRelayLensRoute.lean) certifies the full routing
  table and the conversion from an arbitrary Boolean function to a mask.
* [Lens](../../../Rule30/TagRelayLens.lean) proves recurring operation and
  exact observation on ordinary Rule 30 orbits.
* [Python](tag_relay_lens.py) reuses the routing data. The focused
  tests independently simulate all 2,048 payloads and check two
  four-test runs including the eastward crossings and returns.

```sh
lake build Rule30.TagRelayLens
make orbit_fast preload_fast
python -m research tag_relay_lens 6 0x40 0x03 0x93 0xfe
python -m unittest discover -s tests -p test_tag_relay_lens.py
```
