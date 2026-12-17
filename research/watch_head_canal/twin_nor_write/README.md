# Three tag commands and a writable result

One station now shows **three consumed bits, the resulting append,
and the two bits handed to its successor**. The same sites and times
work for all four modes, all two-bit inputs and any of the 256
register updates. A sequence of stations can end at the
[Twin NOR cyclic tag panel](../twin_nor_tag/README.md).
Every command, output and alarm is sampled on a single Rule 30 orbit.

For the fixed cyclic tag system `(0,1,01)`, three commands beginning
at phase zero consume the heads below. For any remaining tape `u`
the resulting tape is `u` followed by the append, back at phase zero.

| Mode | Heads | Append | Default update of (A,B) |
| --- | --- | --- | --- |
| D | 000 | empty | A,B |
| 0 | 100 | 0 | A,B |
| 1 | 010 | 1 | NOT B, NOT A |
| S with B=1 | 100 | 0 | 0,A |
| S with B=0 | 010 | 1 | 1,A |

In mode S, the newly appended bit becomes the next A, and the old
A becomes the next B. After two consecutive S blocks both generated
values occupy independently writable cells.

## Raw sites

All offsets refer to the current origin J and starting tick T.

| Observation | Tick after T | Offset from J |
| --- | ---: | ---: |
| Incoming A, B | 0 | +10, +6 |
| First head | 23 | −8 |
| Second head | 26 | −9 |
| Third head | 31 | −13 |
| Append present, payload | 53 | −26, −21 |
| Next A, B | 209 | −89, −93 |

The next origin is J−99. In mode D the payload is ignored.
A single-site intervention is certified **at a station boundary**.
Equality of the earlier payload sample and the committed bit does
not imply that flipping the earlier sample would change the commit.

The first 18 ticks bring the two data cells into a five-state
packet. Two 26-tick transitions expose the heads and append while
preserving all four live states. A 130-tick map converts those
states to the desired output and nine ticks return the data to
the next pair of editable cells. These 209 ticks use 308 bits of
prepared controls, independent of both data bits.

## Replay

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_twin_nor_write 00 SS1
python -m research watch_head_canal_twin_nor_write 00 SS1 --flip 2 a
python -m research watch_head_canal_twin_nor_write 00 SS1 --flip 2 b
python -m research watch_head_canal_twin_nor_write 10 S --update 2310
```

The first run enters the third station at tick 418 with pair 11.
It produces 00 at tick 627. Its terminal tag tape first empties
at tick 713. Site −3 first reads `1001` at tick 83273.
Changing either generated bit at tick 418 prevents both alarms
forever. The last example overrides the default update with a
four-digit table in 00, 01, 10, 11 order.

## Limits and proofs

An arbitrary list of modes gives local three-command transitions.
Chaining these into one tag execution also requires proving that
the appended stream is consumed in order. An arbitrary register
program need not have this property. Every station here carries
only two independent data bits. The endpoint and the control
sequence are prepared in advance.

```sh
lake build Rule30.WatchHeadCanalTwinNorWriteResult
python -m unittest discover -s tests -p test_watch_head_canal_twin_nor_write.py
```

* [Write](../../../Rule30/WatchHeadCanalTwinNorWrite.lean) verifies the
  station for any prescribed pair map.
* [Read](../../../Rule30/WatchHeadCanalTwinNorWriteRead.lean) derives all
  head and append samples from finite Rule 30 cones.
* [Program](../../../Rule30/WatchHeadCanalTwinNorWriteProgram.lean) proves
  composition and both alarms at the terminal panel.
* [Edit](../../../Rule30/WatchHeadCanalTwinNorWriteEdit.lean) proves a
  restart at any station with a new pair. The alarm is monitored
  from the original tick zero, including the entire earlier run.
* [Result](../../../Rule30/WatchHeadCanalTwinNorWriteResult.lean) proves
  three actual source transitions, the commit and its edit law.
* [Replay](watch_head_canal_twin_nor_write.py) uses raw Rule 30
  windows for all observations and a separate check of the source
  transitions. Finite replays check the first alarm through the
  predicted positive time. Lean covers the entire infinite future.
