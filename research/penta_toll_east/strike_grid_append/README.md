# An append that survives arbitrarily many removals

[Append.control](../../../Rule30/PentaTollEastStrikeGridFifoAppendControl.lean)
gives two initial rows that differ only at site 7. For any fixed
nonnegative integer `m`, one starts with `m+1` zeros and the other with
a one followed by `m` zeros. Each has the same western row and can
have any shared finite eastern patch from site 8 onwards.

* The initial zero is removed. Eventually the queue empties. One
  fixed [spatial word](../../../Rule30/PentaTollEastStrikeGridFifoPlate.lean)
  first appears 69,537 ticks after that last removal and repeats
  every 524,288 ticks forever. An [18-tap test](../strike_grid_fifo/README.md)
  at site −881 gives the same answer 978 ticks later.
* The initial one appends two ones immediately. The same `m` zeros
  reach the same physical head as in the first run. Then the newly
  generated pair reaches the head, enters a permanent two-step loop
  and keeps the detector silent forever.

The result applies to every queue length. The western commands encode
the initial word after the first bit. The [encoding](../../../Rule30/PentaTollEastStrikeGridFifoAppendControl.lean)
fixes its periodic tails for each choice of that suffix. The proof
does not provide a single pair of periodic tails for all suffixes.
The generated part of the queue has length at most two. This is a
decidable example of delayed feedback.

## Autonomous queue operation

The queue starts with any finite Boolean word `p`, including the empty
word. The control flag `q` starts low. One operation takes
`B = 524288` Rule 30 ticks. Write `a` for the head, with zero used on
an empty queue.

1. Remove the head if present.
2. If `a = 1` and either the old flag was low or the remaining queue
   is empty, append `11`.
3. Set the flag to `q OR a`.

[Append.initial and Append.law](../../../Rule30/PentaTollEastStrikeGridFifoAppendLaw.lean)
prove these equations for every step. No step takes the original input,
an instruction number or a termination answer as an argument. The
time-dependent formulas in the proof describe the state that satisfies
the equations.

Before all original symbols have been removed, the queue equals the
unread suffix of `p`, followed by `11` exactly when some earlier head
was high. The first high thus appends even with an arbitrary number
of original symbols still unread. Later high heads leave that pair at
the back. After the last original symbol has gone, the queue is either
empty forever or cycles through `11,1,11,1,…`.

## Physical observations

At tick `B*k` on the unedited orbit, site 7 is the actual head, with
default zero. While `k < p.length`, site 2 is the flag. The two sites
are directly visible in the initial packet of each slot. The controller
loads the next original head from the western row. It computes the flag
using the current packet. On the final input slot it hands off either an
empty packet or the generated pair to the same recurring
[Reference](../../../Rule30/PentaTollEastStrikeGridFifoControl.lean) command.

The [slot proof](../../../Rule30/PentaTollEastStrikeGridFifoAppendPath.lean)
and [register theorem](../../../Rule30/PentaTollEastStrikeGridFifoAppend.lean)
also decode the two variables after that handoff. With `c` the bit at
site 3 at offset 69,537, the flag is the boundary bit at site 7 if
`c = 1`, and the boundary bit at site 2 otherwise. The queue is empty
exactly when boundary sites 2 and 7 read `10` and `c = 1`. A single
sample at site −8 at offset 69,556 also reports emptiness.

| Western command | Next head or transition | Packet on flag low | Packet on flag high |
| --- | --- | --- | --- |
| `0` | Next original head is zero | 3 | 0 |
| `1` | Next original head is one | 4 | 1 |
| `E` | Original word exhausted | 0, empty | 1, pair |
| `R` | Recurring terminal operation | Remains empty | Alternates 1 and 4 |

The columns give the next packet, using the updated flag. The first
three commands route the new flag through packets 3 and 4 at offset
69,537. Both trajectories are silent at both protected launches.
The last eight western operations select the destination.

| Command | Final operations | Landing phases for low and high |
| --- | --- | --- |
| `0` | `0,0,0,0,0,1,2,4` | 3, 4 |
| `1` | `0,0,0,0,0,0,2,6` | 6, 2 |
| `E` | `0,0,0,0,0,0,6,4` | 4, 2 |

The `R` command uses its own five-label return. After the handoff,
site 7 stays high on a live queue. Site 2 alternates high on `11` and
low on `1`. [Append.recurring](../../../Rule30/PentaTollEastStrikeGridFifoAppendControl.lean)
proves both readings for every return.

## A single spatial word

[Plate.alarm](../../../Rule30/PentaTollEastStrikeGridFifoAlarm.lean) is an
ordinary `Rule30.Detector`. It compares **one contiguous 118,695-cell
word at sites −118687 through 7** on a single row. The word is the
same for all input lengths and all eastern patches. On the
[Append installation](../../../Rule30/PentaTollEastStrikeGridFifoPlate.lean)
its starts are exactly

    t = 524288*k + 69537    where the queue at slot k is empty.

This is an all-tick theorem. The matching observer needs no other
sample or alignment check. A late listener can find a new match
in fewer than 524,288 ticks once the queue is empty.

The construction uses the common western strip of the five-label
launches. They agree on the 128,126 western cells occupied by the
first launch, eight operations and the second launch. The matching
word takes 118,687 of those cells and the eight cells of packet 1.
Every empty slot presents that word.

The converse is independent of the particular installation.
[Plate.forces](../../../Rule30/PentaTollEastStrikeGridFifoAlarm.lean) shows that
on *any* row a match guarantees the 18 future readings. Retain the
unknown eastern cells and extend the west by a canonical launch.
The extension forces both traces. The last required sample is 117,806
ticks after the spatial word at site −881. Its cone reaches exactly
site −118687 on the left. Every earlier sample also fits. Thus all
18 readings hold on the original row. The all-tick uniqueness theorem
for those readings excludes every false spatial occurrence.

The replay regenerates the spatial word from the two launch commands
and checks each observed packet against the full word. The SHA-256
digest of the ASCII bits, without a trailing newline, is
`64426fbaf40306c2c1034f338e0e1597c3470d500ce254600bf4e387d3f1edc1`.

## One fixed site

[Append.pulse](../../../Rule30/PentaTollEastStrikeGridFifoAppend.lean) proves
the following characterization at every candidate tick `t`.

    Sparse.probe x t  ↔  ∃k, t = B*k + 70515 and the queue at k is empty.

[Append.exactTimes](../../../Rule30/PentaTollEastStrikeGridFifoAppend.lean)
consequently gives all starts. There are none if `p` contains a one.
Otherwise they are `B*(p.length+n)+70515` for every `n ≥ 0`. The final
sample of each test is at `t+116828`. Every sample is taken strictly
after the first empty boundary. A late observer can discard all prior
history. A new complete test finishes within 641,116 ticks of arrival
after the queue empties.

## One moving site

With a blank east from site 8 onward, the
[Leap path](../../../Rule30/TrackLyricLeapQueue.lean) reads −8 at offset
69,556 and `t+8` on all other ticks. This path uses the same formula
on every input. Its value is high exactly on that offset in an empty
slot. It needs the absolute time and permits large jumps.

## A cyclic tag system

[Plate.simulation](../../../Rule30/PentaTollEastStrikeGridFifoDetector.lean)
satisfies the repository's `Simulation` definition for every input to
the one-bit FIFO. A source transition advances exactly 524,288 Rule
30 ticks. A live transition contains no spatial alarm, including at
its first tick. A halted configuration fires after 69,537 ticks.

[Tag.simulation](../../../Rule30/PentaTollEastStrikeGridFifoTag.lean) handles
the ordinary cyclic tag rule list `[11, ε]` on a restricted family.
The slots start at zero. Eligible words have odd length. Their first
one, if present, must be at an even index. Every later one must be at
an odd index. The full tape at each command agrees with the FIFO.
The first one appends `11` in the even phase. The pair reaches the
head in the odd phase, where a one appends nothing. The next singleton
therefore appends a pair in the even phase and the cycle continues.

For each `m`, [Tag.control](../../../Rule30/PentaTollEastStrikeGridFifoTag.lean)
covers both `0` and `1` followed by `2*m` zeros with the same encoding
and detector. The western tail can depend on `m`. No unrestricted
`CTS.Certificate` or universality result follows.

## A second queue rule

[Stem.law](../../../Rule30/PentaTollEastStrikeGridFifoStem.lean) realizes the
original [bounded FIFO rule](../strike_grid_fifo/README.md) with
the pickup held low on any nonempty word `p ++ [b]`. This version
removes original heads until one symbol remains. Only a singleton
one appends `11`. The physical head again occupies site 7. A terminal
zero drains, and the same 18 readings recognize exactly the empty
slots. A terminal one starts perpetual feedback. The result hence
depends on the last symbol for this rule.

## Replay

The [Python replay](penta_toll_east_strike_grid_append.py) evolves the
raw Rule 30 cone with exact western cuts at each slot. It verifies
the packet, head, flag, two launches, empty report and next packet
against an independent implementation of the queue law. Use `--scan`
to check the fixed detector at all possible starts. On a blank eastern
patch, `--leap` also checks every tick of the predetermined path
reading −8 on the pin phase and `t+8` otherwise. Away from the pin
this path stays beyond the initial data's light cone.

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_append 00 --count 4 --scan
python -m research penta_toll_east_strike_grid_append 10 --count 4 --leap
python -m research penta_toll_east_strike_grid_append 010 --data 011
python -m research penta_toll_east_strike_grid_append 010 --stem
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_append -v
```

For `00` and `10`, the commands are `0,E,R,R,…` on both rows. At
the second boundary the queues are respectively empty and `11`.
The two rows differ at just one cell at startup. The tests also check
the finite abstract law exhaustively through length eight and compare
all aligned odd words through length nine against the tag rule.

## Extensions

The [two-rule receiver](../strike_grid_cyclic/README.md)
covers all finite words by tracking occupancy of the homogeneous
generated suffix. The [overwrite port](../strike_grid_write/README.md)
uses a generated pair to write prescribed or live symbols. A written
zero can drain or restore the pair, according to the chosen command.
