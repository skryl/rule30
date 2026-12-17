# A scout can recognize a Queue contact without counting zeros

Two main pairs of cells read [Queue](../../compass_queue/overview/README.md). One follows
the head, the other supplies the timing for writes. In the
[earlier protocol](../local/README.md) each pair counted its leftward
steps and the latest run of zeros. **Neither count is needed** if a
temporary pair can travel from the source to each waiting pair. A
lane needs at most one such scout, even if its flight lasts longer
than a strobe interval.

The [two exact criteria](../../../Rule30/ForwardScout.lean) cover empty-tape
halting and a one at a designated phase, for every cyclic tag program
and finite input. Every observation is on the current unedited row.

The observer is external. The main pairs keep their positions. Each
can tell when its scout has reached it. A failed scout can be discarded
and a new one started at the source. The distance to that source is
unbounded. A separate walker still recognizes its return to an origin.
This is a reduction in bookkeeping. A raw local Rule 30 halt signal
for arbitrary programs remains open.

## Follow the moving pair 01

Let ray r mean physical site t+r at tick t. The source pair occupies
rays −3 and −2. At a strobe its right cell is one. The two main pairs
start here after reading the fixed-size program header. The strobe
interval P is fixed by the header size.

1. Move the main pair west one site per tick while it reads 01.
   At the first different pair, remember **left** for 11 and **right**
   for either 00 or 10. Now follow its rays east one site per tick.
2. At the first subsequent strobe start a scout at the source. Move
   it west one site per tick while it sees 01. Ignore other strobes
   while it is active.
3. If it reaches the main pair, accept on 01 for left, or on
   01 or 11 for right. If the test fails, or if the flight stopped
   short, discard this scout. Try again at the next strobe.
4. On success record the phase modulo seven and rearm the main
   pair where it is. The phase clock counts only rightward ticks
   of the main pair, modulo 7P. A phase of 1 reads one. A phase
   of 2 calls for a second search, where 1 means zero and 4 means
   empty.

The rear lane switches to its cycle of three timing signals after
its first empty read. Only the front lane reports a program halt.
The [walker velocities](../local/README.md#steering-the-walker) are
unchanged.

## Why the meeting works

Let D be the distance down from ray −2 to the first lower one at
the start of a search. Write D = 2h + e with e either zero or one.
These numbers are used only in the proof. The main pair waits on
rays −3−2h and −2−2h. Its remembered side is left precisely when
e is one. Each scout closes two cells of separation per tick and
reaches the waiting pair after h ticks if it survives that long.

If the new distance is E, the scout sees exactly floor(E/2)
initial pairs 01. On departure from that pattern the right cell is
zero for even E, and the pair is 11 for odd E. In particular, for
even D and E = D+1, the test must accept 11 even though the flight
itself normally continues only on 01.
[Flight](../../../Rule30/ForwardScoutFlight.lean) proves that the test accepts
precisely the strict improvements E > D.

## Why a failed flight cannot hide a success

Consider the first later strobe that clears the original band. Every
earlier scout sees E at most D. Since the successful strobe clears
the whole D band, it also clears that earlier E band. The
[contact time bound](../../../Rule30/ForwardDuetPath.lean) says this cannot
happen until strictly more than floor(E/2) ticks after that scout
starts. But the failed flight ends exactly at floor(E/2). So even
a scout that crosses intervening strobes is gone before the next
required launch.

[Schedule](../../../Rule30/ForwardScoutSchedule.lean) verifies the retry
rule. [Clear](../../../Rule30/ForwardScoutClear.lean) proves the separation.
[Search](../../../Rule30/ForwardScoutSearch.lean) connects the result to each
valid Queue contact. [Transfer](../../../Rule30/ForwardScoutTransfer.lean),
[Prime](../../../Rule30/ForwardScoutPrime.lean), [Write](../../../Rule30/ForwardScoutWrite.lean)
and [Run](../../../Rule30/ForwardScoutRun.lean) carry the invariant through
setup, whole programs and writes of arbitrary length.

## Replay

~~~sh
lake build Rule30.ForwardScout
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_scout.py
python3 -m research forward_scout --rules 1,0 --word 1 --events 4 --verify
~~~

The [four report windows](../../../docs/queue-readout.svg) show the original
one at tick 35,081, a generated one at 293,135, a generated zero at
2,357,522 and an empty tape at 3,143,956. In this example the front
pair itself is 01 in **all four** reports. The program uses contact
timing to distinguish them. The replay logs the main pair positions
and every scout reading for the independent native check. Its event
limit is a test parameter.
