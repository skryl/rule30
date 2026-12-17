# Two moving samples per command, with erased or delayed readings

On the original [Queue](../../compass_queue/overview/README.md) encoding, a moving reader can
recover a ternary head on **every** command, even after the tape empties.
The three answers are zero, one and empty. Each window needs two out of
three cells. The missing channel can change on every window. Any finite
number of whole windows can be missed per step.

The [total query](../../../Rule30/DoubleRelayBobbinTrackRetryAnswer.lean) is
`Retry.Reader.stopped`. On a valid installation it answers true at
command n exactly when the literal cyclic tag tape has emptied by n.
Applying `Retry.Reader.universal` to the fixed eight-rule program gives
a report iff the input two-counter machine halts, even if we discard
completed reports except on an arbitrary unbounded set of command indices.
The encoded row and its two blank exteriors are independent of the losses.

**This is an external reader.** It keeps unbounded integer counters,
uses a common clock, and chooses moving sites and times. The proof gives
neither an autonomous queue clock nor a fixed Rule 30 detector. Erasing a
reading leaves the orbit intact. Changing a Rule 30 cell can change its future.

## The three cells

Write P for the header's strobe period, j = 3n for the head address,
D = 2^j, and t for the nominal opening tick. A ray a at tick u means
physical site u + tap(a). For each nonnegative integer r, observe

| Channel | Ray | Tick |
| --- | ---: | --- |
| H | j+1 | t + P D (1 + 8r) |
| A | j+2 | t + P D (1 + 8r) |
| Z | j+2 | t + P D (3 + 8r) |

Let R be the value of tap(j+2) on the bare panel stream at strobe
2^(j+1), computed from the common header. [Parity](../../../Rule30/DoubleRelayBobbinTrackRetryParity.lean)
gives the complete table.

| Actual head | H | A | Z |
| --- | ---: | ---: | ---: |
| empty | 1 | R | 1 |
| 0 | 1 | 1−R | 0 |
| 1 | 0 | 0 | R |

All three rows have XOR equal to R and pairwise Hamming distance two.
Any two cells identify the answer. Keeping H and Z avoids the reference
calculation altogether. The proofs `disregards` and `received` permit an
arbitrary value at the missing position and arbitrary individual whole
period delays on the retained positions.

There is also a separate [one-cell report](../../../Rule30/DoubleRelayBobbinTrackRetrySignal.lean).
Use A if R is one, otherwise Z. That cell is high exactly for empty.
The command path in this version uses the original variable extension
comparison on high commands. The two-pass version below removes that
comparison.

## Cold start and execution

1. Read the fixed finite header once, before the first strobe. The
   [survey](../../../Rule30/DoubleRelayBobbinTrackRetryBoot.lean) starts at t = 0.
   On a one advance the nominal time by P D, on a zero by 3 P D.
   Advance j by three each time. Stop on empty. This costs one window
   per initial bit plus one for the end. Discard the bits and retain the
   length m. A budget of n+1 survey windows suffices to answer a request
   for command n. If no end appears, the initial length exceeds n and
   at most n bits could have been consumed.
2. Initialize the [cursor](../../../Rule30/DoubleRelayBobbinTrackRetryCursor.lean)
   to nominal time zero and rear address e = 3m. Actual readings remain
   strictly chronological. In each new window read the two cells for the
   current command. Let B be twice the count stored for phase n modulo
   the number of rules. Its bit length equals three times that rule's
   length, including B = 0 for an empty rule.

| Answer | Nominal increment | Rear increment |
| --- | ---: | ---: |
| 1 | P (D + 2^e B) | bit length of B |
| 0 | 3 P D | 0 |
| empty | 7 P D | 3 |

3. Increase j by three even after empty. The exact launch-rank identity
   proves that the new nominal time still denotes the encoded tape.
   The [reader](../../../Rule30/DoubleRelayBobbinTrackRetryReader.lean) uses no
   tape, historical band comparison or externally supplied initial size
   in the execution pass.
4. To keep actual times increasing, accumulate missed periods during the
   survey. At its final tick L start execution with r = floor(L/(8P))+1
   plus any new misses. Each later command replaces r by ceil(r/8)
   plus that command's misses. [Lag](../../../Rule30/DoubleRelayBobbinTrackRetryLag.lean)
   proves that even the earliest retained cell is later than the full
   previous window. After k clean commands the lag falls to at most
   floor(r/8^k)+1. Large absolute delays and moving addresses remain.

## Literal replay

The one-rule program `0` on initial tape `1` produces a zero, consumes
it, then stays empty. With no whole windows missed and A omitted, each
entry below gives the physical tick, site and observed bit.

| Stage | H | Z | Answer |
| --- | --- | --- | --- |
| Survey 0 | 64, 48, 0 | 192, 168, 0 | 1 |
| Survey 1 | 576, 549, 1 | 1600, 1571, 1 | empty |
| Command 0 | 2112, 2096, 0 | 2240, 2216, 0 | 1 |
| Command 1 | 6720, 6693, 1 | 7744, 7715, 0 | 0 |
| Command 2 | 40512, 40476, 1 | 48704, 48667, 1 | empty |
| Command 3 | 327232, 327191, 1 | 392768, 392725, 1 | empty |

[Python replay](double_relay_bobbin_track_retry.py) accepts a fresh
Queue observer, with a callback giving the missed channel and count.
The tests compare command dates against literal cyclic tag runs, check
all omissions, include an eight-phase empty control and verify a short
run independently on its ordinary Rule 30 light cone.

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryAnswer
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_retry.py
```

## A separate recurrent nonempty marker

For the [eight-phase latch](../latch/README.md),
exhaustion of the simulated controller instead leads to repeated
`10000000` at phase zero. [Recognition](../../../Rule30/DoubleRelayBobbinTrackContactSingle.lean)
proves that this exact string can arise at phase zero only on a genuine
singleton sweep. In the first generation any fully consumed letter
leaves at least one four-bit record. In the second generation the suffix
beginning at a high has the wrong length modulo four.

At an authenticated ordinary Queue opening, [nine raw cells](../../../Rule30/DoubleRelayBobbinTrackContactSensor.lean)
test all eight bits and the end. [Latch.Sensor.cadence](../../../Rule30/DoubleRelayBobbinTrackLatchContact.lean)
proves that from any hit the marker returns exactly every forty commands.
The physical opening time plus the original launch offset equals
P · 9,586,983 · 2^(3n) at each such hit, increasing by a factor of 2^120
per return. The authentication of the opening is essential.
