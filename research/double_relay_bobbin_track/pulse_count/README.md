# Variable packets with a three-cell halt alarm

Observe **000 at sites 0, 1, 2** on every tick. On the literal
sixteen-phase tapes below this occurs iff the cyclic tag queue
eventually empties. Every matching record generates its own alarm.
Either input bit can be chosen independently at every position.
There is no promise on the number, positions or order of the matches.

Each packet takes 16 or 32 source commands. The corresponding Rule 30
operation takes 560 or 1120 ticks, with an extra eight-tick variation
in its last detectable marker. One fixed sensor at site 2 can find
the operations, read both fields and detect the result.

The encoder uses the two input bits separately. In particular, b
sets the reserved time for each packet. The two generated physical
pins jointly determine the retry at its end. The alarm detects the
second-sweep writes that guarantee eventual exhaustion. It can precede
many further growing counter rounds. This is a restricted source
family with a regular halting language. The row does not implement
the later counter rounds or arbitrary queue updates.

## Literal cyclic tag source

Write D for the operation that inserts a zero after each bit, and
M(j) for sixteen bits with a single one at zero-based index j.
Let X = 10000000, Y = 0100, A = 0010 and B = 00010000. The table
has these appendants, with powers denoting concatenation.

| Phase | Appendant | Phase | Appendant |
| ---: | --- | ---: | --- |
| 0 | D(A) | 1 | 00 |
| 2 | D(B²) | 3 | M(9) |
| 4 | D(X³) | 5 | 00 |
| 6 | D(Y) | 7 | 0¹⁴ |
| 8 | empty | 9 | empty |
| 10 | D(B³) | 11 | D(X) |
| 12 | D(X²) | 13 | M(15) |
| 14 | empty | 15 | D(XY) |

Each input record is `0 a 0 b 0 !a 0 1` followed by eight zeros.
Concatenate any number of records and append M(13), starting at
phase zero. The first sweep produces the following packets followed
by M(15). When a is high, phase 1 emits two zeros before b has a
chance to emit M(9). Otherwise phase 5 emits them after b.

| a,b | Generated packet | Second sweep | New appendant |
| --- | --- | --- | --- |
| 0,0 or 1,0 | 0¹⁶ | no high | empty |
| 0,1 | M(9) 0¹⁶ | phase 9 | empty |
| 1,1 | M(11) 0¹⁶ | phase 11 | D(X) |

Let N be the total number of records, and let S be the sum of
1+b over the records strictly preceding a given packet. Its initial
command rank is **16(N+1)+16S**. With b high there is a generated
high exactly **9+2a** commands later. Its new write is at the end
of the queue after all the remaining packets and all earlier writes.
The trailer finally appends D(XY).

After two sweeps the exact configuration is phase zero with
D(X^(1+h) Y), where h counts the pairs (1,1). The even phases run
the [Cross cancellation table](../../../Rule30/DoubleRelayBobbinCrossCancel.lean)
on the undoubled word. Each extra zero spends one odd phase without
writing. Starting at (1+h,1), the registers grow by floor(5x/2)
as long as their parities agree. For h = 0 they stay equal and
grow forever, including on the empty list of records. For h = 2^k d
with d odd, they complete k such rounds, cancel the second register
and then empty. Thus **each** positive appendant is sufficient for
halting, even when other packets issued nothing.

## One physical board

The western period is 10, read outward, and the eastern period is 0.
The finite patch extends from 1−2240L, where L is the total slot count,
through site 2. Every initial cell strictly east of site 2 can be
changed arbitrarily. The encoder parses positions 1 and 3 of each
sixteen-bit record. It uses the western inverse of Rule 30 to realize
a column at site 0 that is high except at these offsets from 560S,
and at each offset plus eight.

```
460    480+6a    504    523+2b    547
```

After each quiet interval, the first 100 receiving cells have reset.
A finite kernel calculation checks their evolution for all four input
pairs and all nine choices of keeping or replacing the two pins.

| Offset from 560S | Location | Value |
| ---: | --- | --- |
| 506 | site 3 | a |
| 507 | site 2 | first delivered pin |
| 535 | site 4 | b, even after changing the first pin |
| 555 | sites 0 through 2 | 000 iff both delivered pins are high |

Ordinary runs need no edits. For the causal test one can independently
replace the bits generated at 506 and 535, with different choices
on every packet. With replacements c and d the alarm fires iff c
and d are both high. Other operations still receive their own inputs.
Edits affect the retry and the alarm. They leave the reserved strides
and the literal source unchanged.

## Reading one column without a rank

Find the starts of 110 on site 2. After 18 silent starts the next
marker begins a packet at 560S+460. The marker at relative offset 26
indicates a, the marker at 65 indicates b, and absence at 95 signals
a match. The last marker before 18 silent starts is at 560S+547 on
a match, or 560S+555 otherwise. Consecutive last markers differ by
35 times the first packet's length, adjusted by the change in retry
delay. There are no intervening service marks. A separate five-sample
test reads 01100 at offsets 0,8,9,10,16 on site 2. Its last reading
coincides exactly with a three-cell alarm.

For example, inputs `0111` and `1011` generate highs at source ranks
89, 139 and 171. The latter two write D(X). Physical last-marker
dates are 555, 1675, 2227 and 3347. Only 2235 and 3355 trigger the
three-cell alarm. Clearing the first pin of packet 2 suppresses 2235
and delays its marker to 2235, with 3355 intact.

```sh
python3 -m research double_relay_bobbin_track_pulse_count 0111 1011
python3 -m research double_relay_bobbin_track_pulse_count 0111 1011 --edit 2 0 0
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_pulse_count.py'
lake build Rule30.DoubleRelayBobbinTrackPulseCount
```

The replay executes the literal tag table for a bounded number of
counter rounds and reports whether the queue has emptied by then.
The Lean result is unbounded. In namespace
`Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count`, see
`arrival`, `command`, `appendant`, `scheduled`, `consecutive`,
`opened`, `decode`, `branches`, `reports`, `triggers`, `audible`,
`correct`, `grows` and `delayed`.
