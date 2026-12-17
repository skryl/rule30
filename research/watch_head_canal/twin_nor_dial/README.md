# Two generated cells choose early, late or never

The [Trip outlet](../../cyclic/scan_trip/README.md) now has a complete cyclic
tag interpretation. A 157-tick pair instruction can precede it,
or any finite sequence of such instructions. The two data bits
of the final station supply a timing bit a and an enable b for
the tag program `(0,1,01)` on `a1b0`.

One common sequence of single-row tape layouts shows the actual
tape at **every command** until it empties or forever.
At absolute site **−3**, four consecutive ticks reading **1001**
report emptiness. The detector watches from the initial tick of the
entire orbit. No layout, timing or input parameters enter that test.

| Final pair AB | a,b = NOT B, NOT A | First empty command | Local alarm after handoff |
| --- | --- | --- | --- |
| 01 | 0,1 | 11 | 221 |
| 00 | 1,1 | 14 | 234 |
| 11 | 0,0 | never | never |
| 10 | 1,0 | never | never |

## Replay a generated decision

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_twin_nor_dial 00 1201
python -m research watch_head_canal_twin_nor_dial 00 1201 --flip 1 b
python -m research watch_head_canal_twin_nor_dial 00 1201 --flip 1 a
```

The 1201 instruction writes pair 01 at tick 157. The local empty
tape is displayed at tick 378 and the absolute alarm arrives at
tick 17922. Changing only the generated B at that handoff delays
both by 13 ticks and adds three actual tag commands. Changing A
instead silences both. No assignment occurs in the first run.

## Reading a tape

Let T be the handoff tick and d the Trip outlet position.
The two generated inputs occupy d+105 and d+101 at T.

* T+0, 1, 2, 20, 22 show the first five tapes in the input station
  and first packet conversion. Both live values are needed.
* At command 5 the two nonempty looping branches have reached the
  same tape, phase and future. Three packet states suffice. Rows
  T+164 through T+169 show commands 5 through 10.
* The repeating layouts at T+221, T+226, T+233 and every 13 ticks
  thereafter show the complete remaining computation. They reuse
  the [Link](../meter_thirteen_link/README.md) views at d−3,
  d+2, d+1 and d−2.
* The local clock is monitored from T+174. The first local `1001`
  ends on the first empty display. The detector at absolute site
  −3 monitors from **tick zero**. Its first `1001` follows the local
  one by 129 ticks per 41-cell relay. Both sites remain quiet on
  the other two inputs.

The result is limited to four terminal tapes. The receiver can
respond on two dates selected by live data or remain quiet forever.
It still has a prepared endpoint and bounded timing alternatives.

## Verification

```sh
lake build Rule30.WatchHeadCanalTwinNorDialResult
python -m unittest discover -s tests -p test_watch_head_canal_twin_nor_dial.py
```

* [Dial](../../../Rule30/WatchHeadCanalTwinNorDial.lean) and
  [Boot](../../../Rule30/WatchHeadCanalTwinNorDialBoot.lean) prove the first
  five layouts from two finite cones with a free eastern suffix.
* [Face](../../../Rule30/WatchHeadCanalTwinNorDialFace.lean) and
  [Signal](../../../Rule30/WatchHeadCanalTwinNorDialSignal.lean) recover
  the next six tapes and the live timing signal from Trip.
* [Tail](../../../Rule30/WatchHeadCanalTwinNorDialTail.lean) and
  [Tape](../../../Rule30/WatchHeadCanalTwinNorDialTape.lean) prove complete
  agreement and first local alarm times.
* [Alarm](../../../Rule30/WatchHeadCanalTwinNorDialAlarm.lean) derives the
  absolute site −3 detector from the existing Tempo delivery
  theorem. [Result](../../../Rule30/WatchHeadCanalTwinNorDialResult.lean)
  proves `Dial.result` for every finite pair program and right tail.
* [Replay](watch_head_canal_twin_nor_dial.py) checks raw samples
  and simulates the source separately.
