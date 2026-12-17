# A recurring signal strictly after a bounded queue empties

[Drain.pulse](../../../Rule30/PentaTollEastStrikeGridFifoDrain.lean) proves
that **18 readings at site −881 suffice to recognize an empty
queue on an ordinary Rule 30 orbit**. Every reading is taken after
the queue has physically emptied. The report repeats every 524,288
ticks forever. The observer needs no phase input or access to the queue.

The [single spatial detector](../strike_grid_append/README.md)
also works here. [Plate.drain](../../../Rule30/PentaTollEastStrikeGridFifoPlate.lean)
proves that one 118,695-cell word appears exactly 69,537 ticks into
each empty slot. The proof covers every possible starting tick.

The queue has capacity two. Its four possible words are `11`, `1`,
`0` and the empty word. A uniform western command reads and rewrites
the queue once per slot. An arbitrary finite eastern patch starts
at site 8, followed by zeros. The eastern pickup is sampled on this
same orbit. These results leave open the connection with an unbounded
computational queue.

## Physical queue

Put `B = 524288`. The queue starts at `11` at tick 0. At tick `B*k`
the raw sites 4 and 5 encode its contents. In particular, site 4
is the head with default zero. Every slot removes the head, if any.
Only a singleton one appends. A low on site 168 at tick `B*k+69108`
appends `11`, while a high appends `0`.

| Queue at slot start | Sites 4,5 | Packet at +69,537 | Next queue | Report |
| --- | --- | --- | --- | --- |
| `11` | `11` | 3 | `1` | No |
| `1`, pickup low | `10` | 0 | `11` | No |
| `1`, pickup high | `10` | 2 | `0` | No |
| `0` | `00` | 4 | Empty | No |
| Empty | `01` | 1 | Empty | Yes |

[Fifo.law](../../../Rule30/PentaTollEastStrikeGridFifo.lean) gives the list
operation. [Drain.runs and Drain.registers](../../../Rule30/PentaTollEastStrikeGridFifoDrain.lean)
identify its state with the actual eight cells at sites 0 to 7 and
recover the raw head and empty flag at every slot boundary. A high at
the singleton one writes a real zero. That zero becomes the next head
and is consumed a full slot before the first report.

## An observer that can start late

For a candidate start `t`, apply the following test at site −881.
Use both bases `s = t` and `s = t+113211`.

* Require a low at `s+486`.
* Require highs at `s+82+505*i` for `i = 0,…,7`.

The last reading is at `t+116828`. This is
[Sparse.probe](../../../Rule30/PentaTollEastStrikeGridSparse.lean). On the
[Drain installation](../../../Rule30/PentaTollEastStrikeGridFifoDrain.lean)
the test succeeds exactly when

    t = B*k + 70515    and    sites 4,5 at B*k are 01.

The quantification covers **every nonnegative starting tick**,
including startup and starts crossing slot boundaries.
`Drain.firstEmpty` gives the first accepted start. For a listener
arriving at any tick `a` after the empty packet is present,
`Drain.listener` gives a new accepted start in `[a,a+B)` and the
last reading before `a+641116`. The listener can discard all samples
from before arrival. If the queue never empties there are no starts.

The [sparse flight proof](../../../Rule30/PentaTollEastStrikeGridSparseFlight.lean)
uses a 514-tick blank interval in each command. The eight required
highs are spaced 505 ticks apart. One of them must fall in the blank
interval for any alignment too close to a boundary. Within a protected
flight the low at 486 and the high at 587 distinguish the unique
disruption of a 101-period carrier. The second group of nine excludes
candidate starts in the unprotected part of a slot. These estimates
make the 18 readings equivalent to two 4,096-bit vertical words and
hence to the two spatial Strike words on this installation.

## How the final zero stays silent

[Quint](../../../Rule30/PentaTollEastStrikeGridQuint.lean) uses the two western
commands `27566,286418`, then the five original spins.
[DrainPath](../../../Rule30/PentaTollEastStrikeGridFifoDrainPath.lean) checks
the two launch phases and final landing.

| Packet | First phase | Second phase | Final phase | Next packet |
| --- | --- | --- | --- | --- |
| 0 | 6 | 7 | 3 | 3 |
| 1 | 0 | 0 | 2 | 1 |
| 2 | 8 | 1 | 4 | 0 |
| 3 | 5 | 8 | 5 | 2 |
| 4 | 3 | 4 | 2 | 1 |

Only phase 0 emits. All five possibilities remain distinct at both
launches. Packet 4 carries the consumed zero. It merges with the empty
case only after both opportunities to emit have passed. The first eight
operations are `0,0,0,3,1,3,7,5`. After the standard late preamble,
the final eight are `0,0,0,6,1,2,7,5`. The Python replay computes
both launch phases and the return independently using the nine-state
transition table.

## A one-cell numerical control

Starting with the same western row and packet 3, compare blank eastern
data with the patch `01`. Only site 9 differs. The native replay checks
five whole slots, including **all 2,621,440 possible detector starts**
on each row. It retains enough extra history to complete every test.

| East | Beginning-of-slot queue words | Accepted starts |
| --- | --- | --- |
| Blank | `11, 1, 0, ε, ε` | 1,643,379 and 2,167,667 |
| `01` | `11, 1, 11, 1, 11` | None in these slots |

In the blank case the first empty packet is at 1,572,864. The first
positive test begins 70,515 ticks later. The concrete pickups here are
numerical evidence. The kernel proof of the detector law is uniform
in all finite eastern patches. These five slots give no infinite
silence claim about the `01` patch.

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_fifo '' --drain --count 5 --scan
python -m research penta_toll_east_strike_grid_fifo 01 --drain --count 5 --scan
python -m unittest discover -s tests -p test_penta_toll_east_strike_grid_fifo.py -v
```

[Replay](penta_toll_east_strike_grid_fifo.py) reconstructs the western
stock of the repeated command and carries every required eastern cell
forward using the exact [cut theorem](../../../Rule30/PentaTollEastStrikeGridStock.lean).
For the all-start scan the sensor near the end of a slot needs 881
extra western cells. The replay builds a two-slot prefix and keeps
another 116,828 ticks for tests that start in the final slot.

## Control experiments and variants

These use different western rows. Changing the receiver can also
change the future eastern pickups.

* [Fifo](../../../Rule30/PentaTollEastStrikeGridFifo.lean) emits a heartbeat on
  each removal from `11`. Its period is 1,048,576 ticks while the
  queue stays alive. A preceding pair of words and one high in the
  next expected window certify a missed beat. With a blank patch the
  first five words are `11,1,11,1,0`. Changing site 10 with `001`
  gives `11,1,0,ε,ε`.
* [Closed](../../../Rule30/PentaTollEastStrikeGridFifoClosed.lean) gives an
  unconditional infinite heartbeat control. The same repeated
  command always appends `11` on a singleton one. The two initial rows
  differ only at site 7. A singleton one produces starts at
  `1048576*n+594803` forever. A singleton zero drains and produces
  no starts. This holds for every shared eastern patch.
* [Bell](../../../Rule30/PentaTollEastStrikeGridFifoBell.lean) uses four
  launch labels. Its positive report starts one slot earlier, on
  the terminal zero. [SparseDelay](../../../Rule30/PentaTollEastStrikeGridSparseDelay.lean)
  proves that testing two successive reports is equivalent to keeping
  the first nine samples of the older slot and the last nine of the
  newer one. This comparison needs history from the preceding slot.
  The five-label Drain construction above gives a fully post-halt test.

The [Canal Meter](../../watch_head_canal/meter/README.md) couples a moving sender
to a stationary queue. The FIFO here uses a raw eastern cell in the
protected Grid receiver. [Track heartbeat exclusions](../../track/heartbeat/README.md)
concern raw periodic columns of particular left-bounded installations.
The Grid uses a periodic western supply and observes a fixed local
pattern. Periodicity of the accepted starts makes no assertion that
the entire raw column is periodic.

## A post-drain control with an infinite negative case

[Reference](../../../Rule30/PentaTollEastStrikeGridFifoControl.lean) closes the
pickup and keeps the five-label detector. Its return sends labels
0 through 4 to packets `1,0,1,4,0` using the final eight operations
`0,6,0,3,7,3,4,1`. For every finite eastern patch the same west works
for two initial rows differing only at site 7.

| Initial queue | Subsequent queues | All stationary starts |
| --- | --- | --- |
| `0` | Empty forever | `524288*n+594803` |
| `1` | `11,1,11,1,…` | None |

Both results cover every tick and need no pickup observations as
hypotheses. [Append](../strike_grid_append/README.md) extends
this control to arbitrarily long initial queues. It allows a newly
generated pair to wait behind previously unread symbols.

## A predetermined moving listener

[Sweep](../../../Rule30/PentaTollEastStrikeGridFifoSweep.lean) reduces the test
to two readings on a fixed periodic path. Take the low 20 bits of the
absolute tick. Read site −8 at residue 593844, site −17 at residue 69556,
and site −524288 otherwise. The listener jumps between these sites.
It does not follow the queue. Test the raw samples for `10` separated by
exactly 524,288 ticks. The test itself has no phase condition.

Away from the two special phases both readings are equal. Their
light cones at the preceding slot boundaries lie in identical western
stock. At offset 69,556, site −17 is a guaranteed low on all five
launch trajectories. The first sample of a successful test must thus
be a high on site −8 in an odd slot. This happens exactly on the odd
empty slots, at tick `1048576*n+593844`.

For Drain, the first empty slot is always odd. The first accepted
moving start is 69,556 ticks after that boundary. Both samples are
strictly after the queue empties. The signal repeats every 1,048,576
ticks. A late listener needs fewer than three slots to finish a new
test. [Reference.moving](../../../Rule30/PentaTollEastStrikeGridFifoControl.lean)
gives the same recurrence on its singleton-zero control and silence
on its singleton-one control.

```sh
python -m research penta_toll_east_strike_grid_fifo 001 --reference --initial 0 --count 3 --scan --sweep
python -m research penta_toll_east_strike_grid_fifo 001 --reference --initial 1 --count 3 --sweep
python -m research penta_toll_east_strike_grid_fifo '' --drain --count 5 --scan --sweep
```

The replay checks every moving start whose second reading is inside
the requested slots. The stationary scan includes additional readings
to finish all tests that start in those slots.

## Transmitting an unbounded source event

[Bridge.cm2](../../../Rule30/PentaTollEastStrikeGridFifoBridge.lean) proves a
**conditional** halting equivalence on both detectors for any listener
arrival time. The [non-erasing terminal sequence](../../../Rule30/TrackAriaResult.lean)
has a queue of length 8 on a recurring residue class modulo 40 when
the source halts. All queue lengths exceed 10 on a nonterminating
source. [Delimiter position 16](../../../Rule30/TrackLyricDelivery.lean) of
the ordinary encoded tape reads high exactly at length 8.

The remaining condition `Bridge.Delivery` concerns the physical
pickup at site 168 on odd slots, while no earlier such pickup has
been high. Every high must come from a source delimiter by the pickup
date. For each starting command number `r`, some later command
`r+40*k` must have an opportunity to deliver a high delimiter while
the receiver still waits. Idle slots are allowed. No delivery
conditions are imposed after the first high. A physical sender
satisfying these requirements remains open.

The unguarded literal input fails an early control. With packet 3 and
the common eastern prefix of the fixed two-counter compiler, the first
four raw pickups are `0100`. The first four pin readings are `0001`.
This numerically triggers an alarm even on a looping input. The
reproduction uses `replay("0000"+"0100000000000000"*672987, 4, drain=True)`
from [the FIFO script](penta_toll_east_strike_grid_fifo.py).

[Admission](../../../Rule30/PentaTollEastStrikeGridFifoAdmission.lean) permits
an ultimately periodic program of four unary pickup gates. The two
digits in each name are the outputs on zero and one respectively.
Only the last eight operations change.

| Gate | Function | Final operations |
| --- | --- | --- |
| `00` | Ignore | `0,6,0,3,7,0,3,7` |
| `01` | Pass | `0,0,0,6,1,2,7,5` |
| `10` | Invert | `0,0,0,0,6,0,7,5` |
| `11` | Force | `0,0,0,6,5,6,4,1` |

[Guard](../../../Rule30/PentaTollEastStrikeGridFifoGuard.lean) ignores the first
`m` complete two-slot cycles, then passes raw pickups. Its restart
theorem identifies the entire subsequent orbit as an ordinary Drain
installation on the evolved eastern word. For `m = 10` every singleton
pickup whose cone fits inside the 672,987-letter common header is
ignored. The first eligible pickup is slot 21. This prevents the
specific startup failure above. `Guard.cm2` still requires delivery
after the guard. [Plate.cm2](../../../Rule30/PentaTollEastStrikeGridFifoDetector.lean)
gives the corresponding `Detector.eventually` equivalence under the
same condition. In particular a cone extending beyond the common
header need not carry useful data.

```sh
python -m research penta_toll_east_strike_grid_fifo '' --drain --guard 1 --gate 11 --count 6
```

This short replay ignores the first pair of slots, forces a singleton
release on the next pair and reports from slot 5 onwards.
