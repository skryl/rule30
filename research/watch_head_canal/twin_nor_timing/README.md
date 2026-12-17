# Two generated tag letters choose the halt time or prevent it

The [two-letter FIFO](../twin_nor_fifo/README.md) now has
**two possible first-empty commands and permanent continuation on
one controller**. One generated letter sets the timing and another
sets the enable. Both survive any number of earlier zero triples.
The detector at site −3 watches from tick zero with no clock input.

For n ≥ 0 take cyclic tag program `(0,1,01)` and starting tape

```text
(100)^(3n) E(a) 010 E(b) 100
E(0) = 100
E(1) = 010
```

| Letters a,b | After drain | First empty command | Local alarm after handoff |
| --- | --- | --- | --- |
| 01 | 0110 | 12n+23 | 221 ticks |
| 11 | 1110 | 12n+26 | 234 ticks |
| 00 | 0100 | never | never |
| 10 | 1100 | never | never |

The family has arbitrarily long inputs, two independent data cells
and a preselected number of drain blocks. The two possible dates
are known for each length. General unknown-time halting and an
unbounded number of independently writable letters remain open.

## A generated decision

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_twin_nor_timing 1 01
python -m research watch_head_canal_twin_nor_timing 1 01 --replace 11
python -m research watch_head_canal_twin_nor_timing 1 01 --replace 00
```

On the first unedited run three 100 blocks append three zeros.
Then `100 010 010` appends 0, 1 and 1. At tick **1254** the first
variable letter occupies **site 20020** and the second is at
**site 20024**. The source tape is `100 000 011`. One more 100
appends zero. Every remaining symbol is now generated.
The 000 block drains the first three zeros, leaving `0110`.

| Intervention at tick 1254 | Empty command | Local alarm | Absolute site −3 |
| --- | ---: | ---: | ---: |
| none | 35 | 1893 | 63942 |
| raise site 20020 | 38 | 1906 | 63955 |
| lower site 20024 | never | never | never |

The proofs allow all four replacement pairs for any original
pair. Edited runs retain the original detector history before
the assignment.

## How the result is read

A [209-tick station](../twin_nor_write/README.md) supplies
three literal heads and two sites for the aggregate append.
The first `4n+4` stations execute `12n+12` tag commands.
The proof tracks the unobserved FIFO remainder by the source
transition law. The schedule represents the fixed zeros.
The two variable bits have distinct physical cells throughout
the drain. Their order at the commit is b,a at offsets +10,+6.
After the last 100 the values at these offsets are inverted.

At handoff `T=209(4n+4)` the [timing outlet](../twin_nor_dial/README.md)
displays the entire tape at every subsequent command on a fixed
schedule. The local clock is observed from T+174. Its first 1001
coincides with the first empty display. With L relays the first
1001 at **absolute site −3** occurs at `T+221+13a+129L` if b=1.
If b=0 that site stays on the same 13-tick rhythm forever.
The receiver has no input besides those four consecutive readings.

## Verification

```sh
lake build Rule30.WatchHeadCanalTwinNorTimingResult
python -m unittest discover -s tests -p test_watch_head_canal_twin_nor_timing.py
```

* [Timing](../../../Rule30/WatchHeadCanalTwinNorTiming.lean),
  [Program](../../../Rule30/WatchHeadCanalTwinNorTimingProgram.lean) and
  [Restart](../../../Rule30/WatchHeadCanalTwinNorTimingRestart.lean)
  connect arbitrary append blocks to the timing outlet.
* [Family](../../../Rule30/WatchHeadCanalTwinNorTimingFamily.lean) proves
  the exact FIFO transitions. [Source](../../../Rule30/WatchHeadCanalTwinNorTimingSource.lean)
  proves the pending tape, the fully generated tape and the
  first-empty commands.
* [Alarm](../../../Rule30/WatchHeadCanalTwinNorTimingAlarm.lean) proves
  the unedited trace, both clocks and control independence.
  [Result](../../../Rule30/WatchHeadCanalTwinNorTimingResult.lean)
  proves retention and the edited traces. The main theorems are
  `Timing.result`, `edit`, `delay` and `controls`.
* [Replay](watch_head_canal_twin_nor_timing.py) samples physical
  rows and checks source commands separately. Finite tests include
  all 16 original and replacement pairs. Lean handles infinite time.
