# A successor record and a separate physical halt signal

On one ordinary Rule 30 orbit, two fixed 202-site words answer
different questions. Both occupy sites −200 through 1 and are
checked on **every tick**.

* The [data word](../expand_signal_record/README.md) appears exactly once.
  Its date identifies the next label and both new counters.
* The halt word appears if and only if that next label is a halt
  instruction. Its first appearance comes strictly after the data
  word. It then recurs every 17 ticks. Otherwise it never appears.

The same installation supports both. All finite program tables
and arbitrary natural inputs are covered. A halted configuration
reports itself. For an instruction that continues, there is still
no autonomous installation of the next counter update.

## Reproduce

```sh
lake build Rule30.TwoExpandSignalCause
python -m unittest tests.python.two.test_two_expand_signal_halt
python -m research two_expand_signal_halt 0 0
python -m research two_expand_signal_halt 1 0
```

The three-label example starts with DECJZ X. A successful decrement
jumps to INC Y. The zero exit halts.

| Input X,Y | Record tick | Next label and registers | First halt tick |
| --- | ---: | --- | ---: |
| 0,0 | 18,439,506 | Halt, 0,0 | 18,440,218 |
| 1,0 | 18,249,408 | INC Y, 0,0 | Never |

The second example reaches the physical halt check at tick
36,499,528. The negative answer holds for the entire future.

## The two-command test

The data record returns a live bit b that selects the next label.
The compiler reads two entries of the program table. Let u be
whether the destination for a high b halts, and v the corresponding
answer for a low b. The compiler supplies both bits even when the
decrement result is unknown. After one hold, two commands apply
the selected predicate to the physical b.

| u | v | Commands | Result | Ticks |
| --- | --- | --- | --- | ---: |
| 1 | 1 | SS | 1 | 354 |
| 0 | 0 | SF | 0 | 354 |
| 1 | 0 | FF | b | 354 |
| 0 | 1 | HF | 1−b | 356 |

F flips, H holds and S sets the bit high. Their durations are 177,
179 and 177 ticks. The last command enters a [periodic
latch](../../../Rule30/Latched.lean). The halt word matches its phase zero
western prefix followed by a one at site 1. The entire test
program is independent of the selected branch. Each row has a
finite input patch of 309 + 144T sites on common period-816 and
zero exteriors, where T is the tick of entry to the latch.

## Excluding early hits

In the namespace `Rule30.Two.Expand.Signal.Stop`,
[inside and quiet](../../../Rule30/TwoExpandSignalSeal.lean) rule out
the halt word on all 27 ordinary three-command windows. The
final two commands require separate checks. The reliable part
of the western prefix rules out all but two ticks.

At 34 ticks before the latch, site 0 must be low. At 17 ticks
before the latch, site −1 must be high. Both differ from the halt
word. [exceptions](../../../Rule30/TwoExpandSignalTurn.lean) proves these
values from two 16-site prefixes during the final excursion,
independently of any material to the east. The data detector is
quiet through the final commands and throughout the latch.

[broadcast](../../../Rule30/TwoExpandSignalBroadcast.lean) treats arbitrary
finite command lists with all four final tests.
[both, accepts and order](../../../Rule30/TwoExpandSignalHalt.lean) prove
the two all-time detector specifications and their strict order
on the same installed row. The Python tests exercise all four
tests with direct light cones, compare the cached command replay,
and show examples where one changed cell affects both signals.

## One cell controls both reports

[Coupling](../../../Rule30/TwoExpandSignalCause.lean) now specifies both
readings **at every tick**, also for a diagnostic intervention.
Just before the first of the two possible data dates, a single
high cell at site −3 is set low. There are two candidate times,
354 or 177 ticks before that date. At the earlier time use a
physical F gate if the incoming port at site 1 is high. Otherwise
wait one gate. [The two cases](../../../Rule30/TwoExpandSignalRedirect.lean)
ensure that a high port meets F. The edit replaces F by S on the
actual row and changes no remaining command.

* The record moves to the other scheduled date. Both dates fall
  strictly after the intervention and strictly before the final test.
* The new halt signal describes the opposite exit. If exactly one
  exit halts, the answer reverses. The test deadline is unchanged.
* When both exits agree about halting the record still moves, and
  the halt detector has exactly its original history.

The theorem `coupled_exits` includes the entire unedited prefix.
The helper `intervention(code)` returns a command index for
`replay`. Multiplying that index by 177 gives its tick for `raw`.
The intervention demonstrates physical dependence. It can force an
impossible exit such as a successful decrement of zero, in which
case the alternate date need not encode any legal successor.
