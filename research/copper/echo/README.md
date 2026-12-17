# A regenerated 0110 reaches a fixed receiver

A live cyclic tag stream can write a marker, carry it to the head
without an alarm, and use **one of its own high bits** to write
another copy. On the next visit the **last zero of that copy** is
a real physical input to [Dart](../dart/README.md). Flipping just that
cell suppresses the stationary report forever.

For every supplied cyclic tag program and tape, a finite patch
between fixed periodic exteriors supports this process. There can
be arbitrarily many earlier unreported visits. The payload can grow
and change between visits. On the quiet input the station stays
silent forever, even if the payload itself emits `0110` or empties.

The [Lean proof](../../../Rule30/CopperEchoContact.lean) checks the entire
ordinary orbit. The observer watches sites 0 and 1 for `01`, or
site 0 for a break in its period-13 rhythm. No phase or time filter
is applied to the alarm.

**Scope.** The input selects which guard is generated. The encoder
chooses a finite number of passes to target and fits a sender to the
later copy. The earlier missed event is a genuine moving queue
marker and tap crossing. No canonical Canal packet is launched and
then deliberately discarded. Detecting an unknown payload halt and
repeatedly delivering from an unprepared sender remain open.

## Regeneration on a live stream

Let M be 24 times the number of payload rules. The [compiler](../../../Rule30/CopperEchoCode.lean)
uses the following M-cell guards, padded with zeros to the right.

| Branch | Initial request | Every later guard | Exclusive writing offset |
| --- | --- | --- | ---: |
| Low | 001000 | 011010 | 2 |
| High | 000100 | 010111 | 3 |

The first six cells are shown in increasing queue order. Offset 2
is the second high of `0110`. Only its rule can emit another low
guard. At offset 3 on this branch the actual tape is now

```text
0 1 0 0 … 0   encoded payload   0 1 1 0 1 0 0 … 0
↑                               ↑
last marker bit                 freshly emitted copy
```

Each encoded payload bit occupies 24 cells with the bit at offset
17. Its rule appends the encoded output of the supplied program.
The intervening guard takes a complete turn around the cyclic table.
Consequently a generation starting with payload s takes M + 24|s|
commands, and the payload at the next visit is the result of exactly
|s| original commands. [Payload](../../../Rule30/CopperEchoPayload.lean) and
[Source](../../../Rule30/CopperEchoSource.lean) prove this induction for
arbitrary generations. Even when the inner tape empties, the
guard keeps the wrapper alive. The [marker scan](../../../Rule30/CopperEchoMarker.lean)
proves first low generation at command three and no quiet marker on
any intermediate tape.

## Two physical contacts on the same run

Number the first generated guard 1. Choose n ≥ 0. At guards n+1 and
n+2 use the command at offset 3, after the exclusive low write.
Both genuine parsed tapes begin with the same pair a,1, where a is
zero on low and one on high. The physical cells are a and the
complement of 1, with a blank corridor in between.

* At the earlier contact [both moving ranks](../../../Rule30/CopperTrackEarly.lean)
  have these literal values. The head travels west while the other
  bit follows its rank east until they meet. The entire encoded
  regenerated payload is simultaneously on its own ranks.
* That crossing finishes within its source command, including
  enough time for the normal gate latency. [Window](../../../Rule30/CopperTrackWindow.lean)
  excludes a canonical packet at **every** station of the return
  line through that interval. The fixed receiver stays silent.
* At the next contact, the first bit is the trailing zero of the
  **regenerated** marker on low. The [later pair](../../../Rule30/CopperTrackSignal.lean)
  emits the canonical packet before the next source step. Its first
  arrival at 0 is the first `01` there. The heartbeat breaks one
  tick later. On high there is no canonical packet at any aligned
  station at any time.

The ordinary orbit contains no interventions. In a diagnostic copy
`oneEdit` changes exactly the later marker's zero at its real moving
rank and resumes Rule 30 immediately. The pair at the receiver never
fires on that copy. The [veto proof](../../../Rule30/CopperTrackVeto.lean)
also rejects all parses with the old head at that contact.

## Verification

The public statements are in `Rule30.Copper.Echo`.

| Statements | Claim |
| --- | --- |
| `regenerated`, `checkpoint`, `execute`, `liveAll` | Rewriting, payload execution and continuing liveness |
| `onset`, `never`, `prior` | First marker, no false marker and earlier unreported visits |
| `missed`, `retry`, `approach`, `regeneratedBank` | Both physical contacts and actual data ranks |
| `exactSignal`, `reported`, `noFalse`, `oneEdit` | Stationary equivalence, packet timing, quiet control and one-cell veto |

```sh
lake build Rule30.CopperEchoContact
python3 -m unittest discover -s tests -p test_copper_echo.py
g++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/echo-bank
python3 -m research copper_echo --native /tmp/echo-bank
```

The [replay](copper_echo.py) checks 1,680 short source runs. In 62
reduced physical runs it checks every intervening tap and both
crossings with one high eastern cell and dates 2 and 102. A sample
of each branch continues through the receiver with a separate veto
test. These shorter physical examples exercise the mounting method.
The compiled dates, unbounded statement and infinite silence are
proved in Lean.
