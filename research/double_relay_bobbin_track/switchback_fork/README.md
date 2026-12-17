# A single raw bit chooses the next live port after growing waits

[Switchback](../switchback/README.md) has a stationary
controller that can run on a periodic exterior. **Fork** adds two
physical ports, arbitrarily long silent intervals, and a stationary
announcement of which site to sample next. Its western exterior is
computably prepared. The increasing schedule is fixed in advance and
independent of the data. Periodicity of that preparation is unproved.

## One-column synchronization

Use the same all-tick detector as Switchback. At site −884 test 24
samples inside a 6,744-tick window, or the equivalent full window.
The following table uses start dates. It applies after any number of
previous questions and does not require the clock, queue size, or
arrival count.

| Two detector starts at | Previous raw answer | Next sample site | Sample tick | Margin after full second window |
| --- | --- | ---: | --- | ---: |
| t and t + 20,954 | 1 | 224 | t + 74,796 | 47,099 |
| t and t + 22,122 | 0 | 202 | t + 32,987 | 4,122 |

[Pairs](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkPairs.lean)
proves these are all the matching pairs. There is precisely one pair
per visit. A listener joining in the middle of a pair can use the
next complete pair. The answer to the announced question is encoded
by the **very next pair**, no matter how long the wait. Detecting
this requires storing only two fixed comparison delays. No service
during the silent interval requires a count of its duration.

[Input](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkInput.lean) proves
that at each sample the row is unconstrained from the chosen pin
eastward. An arbitrary replacement there preserves the mechanism.
The input does not need neighboring marker bits, a second copy or a
particular continuation. [Edit](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkEdit.lean)
specializes this to a single overwritten bit on any visit. It selects
the next announcement, shifts the next live query by 22 ticks and
22 cells, and leaves a valid port for another operation. On an
unedited orbit the actual bit found on the row makes every choice.

## Waiting without sensing extra inputs

[Stock](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkStock.lean) builds
one western row from a sequence w of natural numbers. The same row
works for every eastern input. Initially site 224 is the first raw
pin and every smaller site is prepared. The usual choice w(n) = n
gives growing intervals on a single unmodified Rule 30 orbit.
Each finite prefix uses only finitely many terms of w.

The initial bit reaches a saved state after 28,331 ticks. Before
round n, execute w(n) repetitions of a 41,082-tick wait. Write A(n)
for the start after that wait. Then

```text
A(0)   = 28,331 + 41,082 w(0)
A(n+1) = A(n) + 124,199 + 41,082 w(n+1)
```

[Round](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkRound.lean)
and [Fork](../../../Rule30/DoubleRelayBobbinTrackSwitchbackFork.lean)
give this physical sequence. The saved bit is the answer from the
preceding contact. Each row of the table begins at the listed
offset from A(n). The number in each answer column is the incoming
sixteen-state label. A label 5 produces a pulse 2,109 ticks later.

| Offset | Operation | Saved 0 | Saved 1 |
| ---: | --- | ---: | ---: |
| 0 | Prepare labels | 0 | 3 |
| 18,963 | First identity | 6 | 5 |
| 39,917 | Exchange | 6 | 5 |
| 60,750 | Second identity | 5 | 6 |
| 82,872 | Diagonal sensor | 5 | 6 |
| 96,442 | Save the new bit | 12 or 10 | 13 or 6 |

The actual question is at offset 95,846 on site 202 or 95,868 on
site 224. The save command turns either low into label 0 and either
high into 3. [Clock](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkClock.lean)
proves that successive interactions are separated by
124,199 + 41,082 w(n+1), with the 22-tick signed adjustment from
the chosen contacts. For w(n) = n, eventually **every** interval
exceeds any supplied bound. The control fixes the increasing base
waits. The raw data choose the ports and the adjustment.

## A genuinely appended first sample

[Select](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkSelect.lean)
mounts the initial pin on any chosen command of a live cyclic tag
system. The selected command has physical date T and ray r, so its
absolute sample is at r + T. In the same run, use tick T as local
zero and site r + T − 224 as the spatial origin. The table above
then applies without further programming. The stationary column's
absolute coordinate is r + T − 1,108.

[Mount](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkMount.lean) solves
for the west at that first appointment while leaving every initial
site from r eastward unchanged. All earlier selected-clock readings
are preserved. The literal input and program header remain present.
Afterward the original moving observer still reads **every** command
on this orbit. Each silent wait consists of two 20,541-tick exchanges
of 0 and 3. [Active](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkActive.lean)
uses a long enough stretch of those exchanges to witness the required
moving-clock change for each candidate period.

[Penta](../../../Rule30/DoubleRelayBobbinTrackSwitchbackForkPenta.lean)
selects a report beyond the end of the initial tape. An actual
earlier high command wrote this digit. It steers the new physical
question at offset 124,199 on 224 if high and 124,177 on 202 if low.
The first high pair starts at 49,403 and 70,357. The low pair instead
starts at 91,190 and 113,312. An arbitrarily late trial has the high
pair exactly when the two-counter computation terminates.

**The selected command is external.** Different trials use different
initial western preparations and can place the receiver at different
absolute coordinates. At the first contact the western control is common
to all trials in receiver coordinates. Later Fork visits read
live cells. There is no proof that these are later tag reports.
The construction does not establish an unknown-time universal alarm.

## Raw tests

With w beginning 0, 1 and a zero east, changing just one initial
cell can reverse the second answer without changing the first.
In the two trials below the second answer on the blank control is 1.
Both the indicated initial edit and a direct second-pin edit change
it to 0. The following question moves from (289,480, 224) to
(289,458, 202).

| Initial pin | Second question (tick, site) | Alternative single initial edit |
| --- | --- | --- |
| 1 | (124,199, 224) | Raise site 233 |
| 0 | (124,177, 202) | Raise site 227 |

Two successive live flips at (124,199, 224) and (289,458, 202)
select a fourth question at (495,821, 202). The unmodified run
asks it at (495,843, 224).

```sh
python3 -m research double_relay_bobbin_track_switchback_fork
python3 -m research double_relay_bobbin_track_switchback_fork --east 000000001
python3 -m research double_relay_bobbin_track_switchback_fork --bit 0 --east 001
python3 -m research double_relay_bobbin_track_switchback_fork --waits 0 1 2 --flip 124199,224 --flip 289458,202
TRACK_FORK_FULL=1 python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_switchback_fork.py'
```

The replay covers the receiver on direct input, including every
complete detector start, both twists per wait, every saved label
and the complete 798-cell port faces. The Penta specialization
is a Lean theorem and is beyond the scale of the replay.
