# A generated tag command can set a permanent stationary register

Choose any command of a live cyclic tag execution. A finite patch on
the period-143 [Flare](../../compass_queue/flare/README.md) background to the west
and zeros to the east puts this command into the [Heddle](../heddle/README.md)
circuit. The command reaches raw site 34 on tick T. **From T+66 on,
site 2 contains the command every eleven ticks, forever.** No restriction
is needed on the live cells east of site 34.

A single-column observer can forget the starting time. Slide over
every five successive samples of site 2. Among starting ticks at or
after T, the exact occurrences of `01011` are

* T+65, T+76, T+87, … when the command is high
* none when it is low.

Earlier false positives are allowed. Infinitely many occurrences on
the whole trace are equivalent to a high command. This is a recurrence
test. A finite observation of silence cannot decide it.

## What runs on the same row

The [source proof](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedSource.lean)
shows every command at a physical site and time, in strictly increasing
order. For an index beyond the input, `generated` gives an earlier high
command and its appendant position writing this very bit. Every later
command of the unedited execution is still read correctly.

The construction picks the original command time T and translates its
moving tap to the required gate input. The strict west is reconstructed
backwards with [repair](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedInstall.lean).
All initial cells on and above the translated tap are retained. A
period-143 tail at the new phase still certifies every depth of moving
tap by shifting to a phase-47 cutoff. The physical left boundary of
the patch can be taken at −3−32T, with phase 96−71T there.
`Feed.blank` gives an explicit eastern bound. The construction works
for an arbitrary finite field at sites 2 through the cell before the
command. No later rows are supplied.

For storage put the low 32 bits of `0x198d8a2ce >> 2` at sites
2 through 33, low site first. The proof of [Switch.delivered and
Switch.recurring](../../../Rule30/DoubleRelayBobbinTrackHeddleSwitch.lean) treats
the remainder after site 34 as arbitrary. [Memory.stored](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedMemory.lean)
connects the resulting trace to the actual command.

For every two-counter job a, [Pulse](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedPulse.lean)
chooses Penta.Pulse report ranks after the input. At every lower cutoff
K, termination is equivalent to some k ≥ K having infinitely many raw
marks on `Memory.machine a k`. If the machine terminates, every sufficiently
late installation has infinitely many marks. Otherwise no installation
does. The selected rank, preparation, and T still depend on k. The
statement quantifies over a family of initial rows. It leaves open how
to respond to an unknown first high on one fixed initialization.

## Five gates with a free eastern continuation

Use site 9 as the command port. On entry let A be site 2 and B the
command. Six fixed cells select the result at site 2 on tick T+11.

| Sites 3 to 8 in increasing order | Result |
| --- | --- |
| `001000` | A XOR B |
| `000110` | NOR of A and B |
| `011110` | A OR B |
| `000000` | (NOT A) AND B |
| `110110` | A OR (NOT B) |

[Logic.live and Logic.intervene](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedLogic.lean)
cover all continuations and either replacement bit at either input.
Every later 11-tick round obeys the Heddle feedback law. With the command
placed directly at site 2 instead, one of the first two NOR results
recovers it. That simpler circuit can lose the bit by the first return.

## Replay and change one physical write

Use the two [Penta Bridge](../../../Rule30/PentaBridgeReplay.lean) inputs `10`
and `01`. Their adaptive openings differ. Both write the singleton
given by their second bit B and read it at tick 2776. For each field
the western controller is identical and only the 29 source cells can
vary. The [packed replay](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedFilm.lean)
proves the first 56 incoming cells on each of the four ordinary and
edited paths by kernel reduction. The only edit complements the actual
singleton after sampling it on tick 2776.

| Field | Possible varying initial sites | Edit site | Site at T = 7163 | Site 2 observed later |
| --- | --- | --- | --- | --- |
| Empty | 1613–1641 | 4389 | 2 | B XOR edit at 7165, B OR edit at 7174 |
| XOR | 1620–1648 | 4396 | 9 | A XOR B XOR edit at 7174 |
| Storage | 1645–1673 | 4421 | 34 | B XOR edit at 7229 and every 11 ticks thereafter |

The storage mark first starts after entry at 7228 for a stored one.
[Memory.original and Memory.changed](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedMemory.lean)
prove the opposite recurrence answers. The earlier reads, adaptive
write and exact direct response are in [Bridge.replay, issue and
first](../../../Rule30/DoubleRelayBobbinTrackHeddleFeedReplay.lean).

```sh
make preload_fast orbit_fast
python3 -m research double_relay_bobbin_track_heddle_feed
python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_heddle_feed
lake build Rule30.DoubleRelayBobbinTrackHeddleFeedMemory
```

The tests also flip just site 2 or 9 at the instant of gate entry and
exhaust all 16 possible suffixes in the 11-tick light cone.
