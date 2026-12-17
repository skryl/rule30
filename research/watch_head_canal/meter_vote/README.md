# A three-cell vote drives a live queue

Store the same command in cells 26, 27 and 28. A single wrong copy
leaves the outcome unchanged. The [Meter](../meter/README.md)
runs two full laps before the three input bits affect its next append.
No outside reader computes the majority for the receiver.

| Initial bits in site order | Site 5 at tick 52 | Queue after that append | First vertical `00` at site −26 |
| --- | --- | --- | --- |
| `000`, `001`, `010`, `100` | 1 | `11` | Never |
| `111`, `110`, `101`, `011` | 0 | `10` | Ends at tick 125 |

The alarm checks the same two consecutive samples at all times. It
doesn't need a clock phase or the dates in the table. The vote protects
a **scheduled** decision. A general cyclic tag execution still needs to
generate and deliver its own halt decision during the run.

## Set it up

Use the phase-12 [Canal](../overview/README.md) background through
site 0. Store `0x112015b3` across sites 1 through 63, low bit first,
padding on the east with zeros. Insert the three copies at 26–28.
All higher sites are arbitrary. For a perfect send the word is
`0x1f2015b3`.

At ticks 0 and 26 the head is 1 and the append is `11`. Pair commands
at ticks 19 and 45 remove the first bit. By tick 52 there are only
three possible words across sites 1 through 11.

* `0x153` and `0x3d3` belong to a closed set. The queue keeps cycling
  between `1` and `11`. Site −26 repeats `0111011010101` forever.
* `0x523` gives a low append operand. The queue reads `10` at tick 71,
  `0` at 78 and the empty word at 97. Site −26 first diverges from the
  beat at 125. In a separate experiment, forcing just site 5 high at
  tick 52 restores the beat forever, on all four send inputs.

## How much interference is safe?

On every new row preserve Rule 30 through the indicated site,
inclusive. The entire row farther east can be overwritten afresh
at that tick. It needn't be periodic or even follow Rule 30.

| New row t | Last protected site |
| --- | ---: |
| 1–52, both branches | 63 − t |
| 53 onward, quiet | 11 |
| 53–71, send | 6 |
| 72–125, send | −2 |

These are sufficient bounds. A single common policy keeps site 11
and everything west of it after tick 52. Errors **inside** the
protected region are unrestricted only at the three original input
pins subject to the vote. The one-cell veto illustrates how a later
internal fault can defeat a perfect send.

[Vote](../../../Rule30/WatchHeadCanalMeterVote.lean) checks all eight inputs
with a shrinking cone. [Clock](../../../Rule30/WatchHeadCanalMeterVoteClock.lean)
proves the two full laps, the release and the veto.
[Noise](../../../Rule30/WatchHeadCanalMeterNoise.lean) transports the write and
read certificates through fresh exterior changes on **any** Meter lap.
[Feed.result](../../../Rule30/WatchHeadCanalMeterVoteNoise.lean) combines these
results, including the infinite quiet case.

## Reproduce the discovery

```sh
make meter_search orbit_fast
./meter_search
python -m research watch_head_canal_meter_vote
python -m research watch_head_canal_meter_vote 101 --veto
python -m unittest discover -s tests -p test_watch_head_canal_meter_vote.py
lake build Rule30.WatchHeadCanalMeterVoteNoise
```

The bit-parallel [search](../../../native/meter_search.cpp) tries all 67,108,864
assignments of sites 8 through 33 with prefix `0x33` and sites
34–63 low. It tests adjacent triples, with all ones meaning send,
against the exact three endpoint words above. The scalar, AVX2 and
AVX-512 paths all find one solution **within those restrictions**.
The proof only needs that witness.
