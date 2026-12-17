# A missing high for the empty queue

[Run the three-switch version with a 156-tick startup](https://rule30.computer/#circuits?demo=growth&mode=holly&t=156)

A single Rule 30 column distinguishes the empty tape from **seven**
different live tapes. The queue rewrites the
[three-bit register](../holly_home/README.md) at the same sites
every 69,537 ticks. Each turn reads the tape produced by the
preceding turn. All commands are loaded before tick zero.

## Try the six-rule program

The cyclic appendants are ε, 01, ε, 011, 001, 11 in that order.
Here ε is the empty string. Pop one bit per turn. A 1 appends
the current rule to the remaining tape. A 0 skips the write.
Advance the rule in either case. The empty tape stays empty.

| Input | After one turn | After two | After three | After four | Clock at site −850 |
| --- | --- | --- | --- | --- | --- |
| 101 | 01 | 1 | ε | ε | First missing high on tick 209902 |
| 111 | 11 | 101 | 01 | 1 | Repeats forever |

On input 111 the second turn writes 01 to a remaining 1, producing
101. The fourth turn sees the first appended bit, a 0. That 0
blocks the rule 011. The next turn sees the appended 1 and writes
001. All this happens on one unedited orbit.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_six 101
python3 -m research hidden_tile_holly_six 111 --turns 6
python3 -m unittest discover -s tests -p test_hidden_tile_holly_six.py -v
lake build Rule30.HiddenTileHollySix
~~~

The [replay](hidden_tile_holly_six.py) reads each packet and
scans every complete window at site −850. The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_six.py)
compare the two columns for 278,148 consecutive ticks and find
exactly one difference.

[Six.experiment](../../../Rule30/HiddenTileHollySix.lean) covers all eight
inputs under one program with periodic exteriors. The four inputs
ε, 1, 001 and 101 halt after 0, 1, 3 and 3 turns. For 01, 11, 011
and 111 the column repeats every 417,222 ticks. The queue itself
eventually follows a 12-turn cycle visiting **all seven nonempty
tapes**. The clock ignores these changes.

## Reading and writing

Read sites 4, 6, 7 at the start of each turn. Invert the first
digit and trim trailing zeros to recover the tape.

| Tape | ε | 1 | 01 | 11 | 001 | 011 | 101 | 111 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Physical digits | 100 | 000 | 110 | 010 | 101 | 111 | 001 | 011 |

[Loaded.action](../../../Rule30/HiddenTileHollyQueue.lean) proves that on
nonempty tapes site 4 controls whether the appendant enters the
next tape. The full input packet also has data-dependent support
cells. The proof requires every intermediate tape to stay within
this alphabet.

## An unscheduled alarm

The following times are offsets from the start of a turn. The
[gate](../../../Rule30/HiddenTileHollyEcho.lean) is a single Rule 30 update.

| Tape | Sites −851, −850, −849 at tick 1290 | Site −850 at tick 1291 |
| --- | --- | --- |
| Any live tape | 100 | 1 |
| Empty | 101 | 0 |

[Aligned.trace](../../../Rule30/HiddenTileHollyClock.lean) proves that for
any common command stream, the entire trace at site −850 agrees
with the reference at every other instant. Each empty turn removes
one high. The high by itself is meaningful only at its phase.
There are also two literal alarms that can be checked at **every
tick**, with no phase or command information.

* At site −850 the same 18,080-bit vertical word starts on tick
  965 of each empty turn. Its last bit arrives on tick 19044.
* On that same tick 965 a single 18,447-cell horizontal word
  appears at sites −18929 through −483, inclusive.

[Sync](../../../Rule30/HiddenTileHollySync.lean) proves the vertical word
cannot start at any other time. A period-101 stretch after the
launch has one missing high on empty turns. Eight bits around
that missing high rule out competing starts within the stretch.
A later false start would make the word overlap the next launch.
That forces a phase difference divisible by 101 and predicts a
high at an actual blank 63 ticks before that launch.

[Detector](../../../Rule30/HiddenTileHollyDetector.lean) proves the spatial
word forces that vertical trace, even with arbitrary data farther
east. Every empty turn supplies the spatial word. Both words are
independent of the program and its length. Their occurrence times
also hold for arbitrary sequences of three-bit maps when testing
the value 100.

[simulationDomain](../../../Rule30/HiddenTileHollySimulation.lean) instantiates
the project's simulation relation using the fixed spatial detector.
Initialization requires the source run to stay within the eight
representable tapes. This bounded queue and its physical alarm
leave unbounded storage and universal cyclic tag simulation open.
