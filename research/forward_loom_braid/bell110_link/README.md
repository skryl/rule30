# A generated queue flag reaches a two-sample alarm

On a single Rule 30 orbit the compact [Refrain](../../watch_head_canal/refrain/README.md)
queue writes `0110`, reads a generated one and writes another `0110`.
A stationary receiver waits through its first sample. At the second it
sees a literal, **contiguous** `0110`. A fixed 19-cell alarm appears
exactly once at tick **21,479**. Changing only the initial data cell at
site 45 keeps the same receiver silent forever.

Lean verifies the infinite queue, the physical writes, the two observations
and both all-tick alarm claims. The queue decoder still tracks calibrated
moving taps. The alarm needs only the fixed local pattern.

## Shared setup

The western tape is identical on both inputs. Sites −9 through −1 contain
`000000001`, sites 0 through 12 contain zeros and the block starting at
13 is `0x1ae871ea6a1 | (a << 32)` low bit first, followed by zeros.
Only site 45 changes with the singleton input a.

This is a compact instance of a cyclic tag source whose sole phase marks
a one. Its compiled program appends the four-bit flag on every one.
The zero input exhausts the queue in one pop. Starting from one the queue
contains k+1 flags after 1+4k pops for every k. The restored period-101
field after the second test supplies the moving clock with arbitrarily
many distinct timing taps. The initial west is ultimately periodic.

## How the data cross

| Tick | Input 1 | Input 0 |
| --- | --- | --- |
| 170 | First write `0110` | Already empty |
| 182 | Read the generated one in `110` | Empty |
| 2,878 | Queue `100110`, last four taps `0110` | Empty |
| 10,055 | Sample `010` | Sample `010` |
| 10,079 | Regenerated contact | Regenerated contact |
| 20,130 | Sites 8–12 read `11001` | Sites 8–12 read `01010` |
| 20,134 | Sites 9–12 read `0110` | Sites 9–12 read `1010` |
| 20,141 | Gate byte 255 | Gate byte 95 |
| 20,158 | Contact `000000000` | Contact `000011011` |
| 21,479 | Both alarm patterns start | Neither alarm ever appears |

The first observation uses command 1855 from the [waiting receiver](../bell110_east/README.md).
The second uses command 1938. Both select site 8 when site 9 is high
and site 10 otherwise. The second command routes the result to a final
Holly carrier, allowing the receiver to enter a known quiet trajectory
on a miss. The first miss means that the local gate did not fire. It
does not establish that a complete first packet was rejected there.

The spatial alarm is `1000011110110011101` at sites −890 through −872.
The vertical alarm is `0111101010000` at site −878. Lean checks every
ordinary tick, including startup, crossings and all future times.

## Test the second write

```sh
python -m research forward_loom_braid_bell110_link 1 --check-data
python -m research forward_loom_braid_bell110_link 0
python -m research forward_loom_braid_bell110_link 1 --flip copy0
python -m research forward_loom_braid_bell110_link 1 --flip arrival
python -m research forward_loom_braid_bell110_link 1 --flip pin
python -m unittest discover -s tests -p test_forward_loom_braid_bell110_link.py
```

The four physical bits of the second write occur at sites 2914, 2907,
2906 and 2903 in queue order. On separate runs, flipping any one at
tick 2,878 leaves the earlier write intact but suppresses the alarm.
Use `copy0` through `copy3`. Flipping site 8 at tick 20,130 or site 10
at tick 20,134 also suppresses the alarm. **Lean proves both alarms stay
absent forever in all six cases.** The simulator checks every start through
22,000, sampling the edited tick before the change. The diagnostic runs
need not remain valid tag computations. Some simultaneous changes can
still lead to a signal.

The [support proof](../../../Rule30/ForwardLoomBraidBell110LinkShield.lean)
allows arbitrary changes from site −702 eastward at tick 2,878. The
first receiver still gets its complete command and traveling header.
[Intervention](../../../Rule30/ForwardLoomBraidBell110LinkIntervention.lean)
then computes both gate decisions for each changed copy cell.
[Trip](../../../Rule30/ForwardLoomBraidBell110LinkTrip.lean) and
[Arrival](../../../Rule30/ForwardLoomBraidBell110LinkArrival.lean) handle the
later edits to the passing packet and its selected input.

## Verification and limits

Import [LinkArrival](../../../Rule30/ForwardLoomBraidBell110LinkArrival.lean)
in namespace `Rule30.ForwardLoom.Braid.Bell110Dock.East.Link`.
[Source](../../../Rule30/ForwardLoomBraidBell110LinkSource.lean) proves the
unbounded queue semantics and source mark equivalence.
[Result](../../../Rule30/ForwardLoomBraidBell110LinkResult.lean) proves the
actual `11001`, `0110` and exact alarms on the unedited histories.
[Wall](../../../Rule30/ForwardLoomBraidBell110LinkWall.lean) and
[Clock](../../../Rule30/ForwardLoomBraidBell110LinkClock.lean) connect the
stationary receiver to the moving source clock. The finite replays
independently recover the Lean data.

There are two sample times and two singleton inputs. This establishes
a physical connection on that family. An always-listening receiver for
arbitrarily late marks and a source preserving the necessary traffic
across all inputs remain open.
