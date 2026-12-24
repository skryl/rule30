# A single growing rear gauge and a distributed comparison

[Chase](../chase/README.md) follows the heads with one adjacent pair
and two growing gauges. Its optional timer compares an entire growing
strip on each tick. Here **one growing rear gauge suffices**. A line
of external comparators supplies the front timing. Each stage receives
one comparison flag, reads at most two neighboring Rule 30 cells on
that tick and passes a flag to the next stage on the following tick.

The [stop test](../../../Rule30/QueueDialWakeResult.lean) recognizes
exhaustion of the [fixed Penta source](../../penta/overview/README.md)
exactly for every compiled CM2 instance. It requires no report
calendar. It also distinguishes the earlier stopping and nonstopping
families on the separate original Bobbin table.

**This remains a read-only external observer.** The sensor line can
grow without bound. The probe follows its readings and leaves marks.
A second one-bit lane copies pulses from the most recent mark. The
observer still supplies the rear width, lap progress and program
phase. Absolute time carries the queue encoding. The proof gives no
Rule 30 implementation of these relays or fixed local halt pattern.

## How a pulse travels

Use [Bearing's literal row](../bearing/README.md). A moving ray i is
the physical site t+i at ordinary tick t. Compare each ray with its
tick-one state. Work east to west. A rightmost disagreement persists
on its moving ray. Consequently a test that visits each ray at its
own delay gives exactly the same suffix equality as a simultaneous
test. [Cap](../../../Rule30/QueueDialWakeCap.lean) proves this for
arbitrary nonnegative delays.

The installed patch has L cells, on rays 0 through L−1. Let H₀ be
2^(L−2). Logical age s starts at tick one. Every command starts at
age at least 2H₀.

* On ray i in the patch, test ordinary site s at tick s−i. This is
  one vertical sequence finishing at tick s. Compare with the fixed
  reference obtained on the same rays using s = 2H₀. Those reference
  bits can be recorded during setup. Rays above the patch stay blank.
* West of the patch, pair z covers rays −1−2z and −2−2z. At tick
  1+s+z read the right bit then the left, comparing with Flare
  phases 77+38z and 76+38z. A pair one stage farther west gets
  the incoming comparison flag one tick later and one physical
  site farther west.

[West](../../../Rule30/QueueDialWakeWest.lean) proves that through
the side on ray −1−m the flag means equality on **every ray from
there east** at age s. A discrepancy at one cell clears the flag
for all farther cells along that diagonal. Through a tap of rank j
the flag is high exactly when 2^(j+1) divides s.

## One command

The moving probe starts its first search after H₀ ticks from tick
one. It moves west one cell per tick until its first unequal side.
That side becomes the first mark. Spend H₀ more ticks and load
the input using the usual rear appends. The only width retained
is the rear width R, initialized to H₀.

At the start of a command select the count f from the following
table. H denotes the [Gauge](../gauge/README.md) front width in the
proof.

| Previous answer | f | Period at the inherited mark |
|---|---:|---:|
| Initial mark | 1 | 2H |
| High | 2 | H |
| Low | 4 | H/2 |

1. Start a rear sweep. Count 2f **positive** pulses at the mark.
   If the sweep finishes first, report exhaustion. Otherwise discard
   the partial sweep and start searching on the inherited pair.
2. At each matching pair move west by one site. At the first mismatch
   follow that pair east. Choose the right side if both differ.
3. Count another 2f pulses from the old mark. An unmarked pair copies
   the pulse one stage west per tick. The new pair now reads the
   selected side again. A match to the same Flare bit means high.
4. On a low wait f more pulses. On a high append the current rule.
   Each appended zero takes four rear spans, each one takes six.
   Multiply R by eight per appended bit. Keep the new mark and
   rotate the program.

Pulse and motion delays are equal. If the mark moves from pair z
to z′, every subsequent event in the command arrives z′−z ticks
later. The new pair receives the original pulse stream with exactly
that delay. It sees the echo 4H ticks after contact even if the
search took many ticks. No elapsed search time needs to be stored.

[Read](../../../Rule30/QueueDialWakeRead.lean) identifies the first
discrepancy and its echo. [Timer](../../../Rule30/QueueDialWakeTimer.lean)
establishes the pulse counts. [Window](../../../Rule30/QueueDialWakeWindow.lean)
proves the deadline test. With live word v, R = H · 8^length(v),
so the 4H launch always beats R. With an empty word, R = H and the
observer reports after R ticks. There is no overall time limit.

[Pop](../../../Rule30/QueueDialWakePop.lean) and
[Path](../../../Rule30/QueueDialWakePath.lean) prove the resulting
command sequence. [Travel](../../../Rule30/QueueDialWakeTravel.lean)
and [Probe](../../../Rule30/QueueDialWakeProbe.lean) verify the pulse
copy, trajectory and joins. The trajectory moves east by one site
per tick except during its westbound searches. The unbounded relay
line supplies information that a single isolated pair would lack.

## Independent checks

```sh
lake build Rule30.QueueDialWakeResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_wake
python3 -m research.queue_dial.wake.queue_dial_wake
```

The replay packs the positive comparisons, western comparisons,
mark flags and copied pulses into separate integers. Rule 30 updates
its own unedited row. The native runner checks every tick of the
four command-line examples. A separate tag interpreter checks
the decisions and dates afterward. The larger phase-rotation test
uses a subsampled native trace with every contact and received pulse.

With input `1` and the single appendant `0`, the first high appends
a generated zero. The second search leaves at tick 1,288, finds
its side at 1,290 and reads low at 1,802. After two further front
widths the queue is empty. One unsuccessful rear sweep reports at
tick 3,082. Replacing the appendant with `1` yields three successive
highs and no timeout through the checked prefix.
