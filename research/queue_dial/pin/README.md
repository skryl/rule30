# Two raw cells at each queue command

At tick 4, look at sites 1 and 0 in that order. The pair `00` means
the head is zero. A leading 1 means the head is one. The pair `01`
means the queue is empty. On later commands the same rule works on
two moving sites whose offsets depend only on the command number.

[Lean](../../../Rule30/QueueDialPinResult.lean) proves that the scheduled
alarm occurs exactly once if the queue empties and never otherwise.
The fixed five-appendant compilation gives the same equivalence for
two-counter machine termination. The external source theorem is
[Dudenhefner, FSCD 2022, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
**The schedule is doing computational work.** This construction does
not establish Rule 30 universality.

The [one-cell variant](TONE.md) needs just one positive raw bit for
the alarm. On continuation it reads data later along the same line.
A [moving pair](ROVE.md) can also find its own contacts by scanning
for a raw one. Its stop test uses a low on the selected side.

## What runs on the row

Start with one live cell in a blank row. For queue word w define

```
B(empty) = 0
B(b :: v) = 4 + 2b + 8 B(v)
```

Advance for B(w) ticks and shift left by B(w). This is the input
patch. Its outer ones are at −2B(w) and 0. Every site outside is
zero, and each word produces a different patch.
[Size](../../../Rule30/QueueDialPinSize.lean) proves the patch itself
supplies the initial length. From here on Rule 30 runs without edits.

[Clock](../../../Rule30/QueueDialPinClock.lean) computes a distance
D(j) on a separate, input-independent single-cell orbit. At age 2^j,
find the first one strictly west of the easternmost one and measure
their separation. At every age k·2^j the bit at this distance from
the east equals k mod 2.

## What the observer does

For command n starting at zero, set j = 3n. At the scheduled tick t
read exactly two bits, at sites t−D(j+1) and t−D(j+2).
[Gate](../../../Rule30/QueueDialPinGate.lean) proves the decoding rule.
The observer starts with H = 1 and R = 8 raised to the input length.
It recovers R by finding the smallest power of eight strictly greater
than half the span of the initial patch. It keeps the cyclic program.

* For a zero head wait 24H ticks. For a one head wait 22H ticks.
* Only on a one, process the current appendant. For each appended
  symbol b, wait (4+2b)R ticks and multiply R by eight.
* Multiply H by eight, advance the program phase, then sample again.

The [timing identity](../../../Rule30/QueueDialPinLeap.lean) and
[path proof](../../../Rule30/QueueDialPinPath.lean) show that whenever
the current word is v,

```
B(w) + t = H · (B(v) + 4)
R = H · 8^length(v)
```

No copy of v is used in the schedule. The widths, timing and tap
calculation are unbounded external resources. For example, with
input `1` and cyclic appendants `01`, empty, empty, the replay gives

| Command | Tick | Sites | Raw | Meaning |
| --- | ---: | --- | --- | --- |
| 0 | 4 | 1, 0 | 11 | one |
| 1 | 442 | 435, 433 | 00 | zero |
| 2 | 634 | 618, 610 | 11 | one |
| 3 | 2042 | 2015, 2013 | 01 | empty |

## Why the gate matters

With input `1` and the sole appendant `1`, the queue never empties.
At tick 6, the first two moving offsets already display `01`.
The scheduled reader skips that tick.

There is a stronger [obstruction](../../../Rule30/QueueDialPinLimit.lean).
In the frame moving east one site per tick, every input starts on a
single common orbit. Every future of raw input `00010` is also a future
of the earlier raw input `10000`. Only the first empties on the fixed
table. Even a test of the entire future comoving orbit, tried at every
tick with the input length available, cannot give the right answer
on both. This covers freely translated pattern searches. A detector
at a fixed physical site or with its own time reference is outside
this statement. These witnesses are raw table inputs.

## Reproduce

```sh
lake build Rule30.QueueDialPinSize Rule30.QueueDialPinLimit
make orbit_fast
python3 -m research.queue_dial.pin.queue_dial_pin
python3 -m unittest tests.python.queue_dial.test_queue_dial_pin
```

The [replay](queue_dial_pin.py) checks the full input patch against
the single-cell light cone, then obtains each pair from a forward
orbit. The source interpreter runs only for comparison after sampling.
The visit bound limits the demonstration. No such bound occurs in
the proof.
