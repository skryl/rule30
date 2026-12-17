# One Queue pair for reading and write timing

The same pair of adjacent cells that reads the head can also find
the end and time the next write. This removes the separate rear
reader and the initial pass to find the tape length. The first
command starts at the first strobe. Appending a bit requires one
internal scan, one extra contact and one return to an origin.

[The two equivalences](../../../Rule30/ForwardSolo.lean) cover **every cyclic
tag program and input**, for both an empty tape and a one at a
designated instruction. In particular, emptiness during a write
can never by itself trigger a report. The example below illustrates
why this matters.

The observer still uses a temporary [scout](../scout/README.md), a
walker with a fixed origin and control shared across distant sites.
The main pair can restart at the moving source after a write. This
can be an arbitrarily large jump. Each restart selects cells already
on the same unedited Rule 30 row. It changes no bit of that row.
A halt signal that Rule 30 itself produces locally for an arbitrary
program remains open.

## One program that must never report empty

Install the one-entry program appending 1 and start with tape 1.
Each command takes a one and appends a one. The queue never drains.
Yet every append begins with an empty remainder. An alarm enabled
during that internal scan would give a false positive on the very
first command.

Only a command read can trigger the alarm. In the first two
commands the walker's returns are at ticks 69,184 and 556,608.
Each internal scan sees empty and each real read sees one. The
inductive invariant proves this separation for any number of steps.

## What the pair does

The [Queue encoding](../../compass_queue/overview/README.md) is unchanged. Use the
[stationary header read](../../../Rule30/ForwardLocalHeader.lean) to load
the program. The dimensions determine a fixed strobe interval P.
At tick P begin on the source pair, at sites P−3 and P−2. The
walker starts at zero. A single mode bit starts low and goes high
after the first return.

Use the same [strict searches](../../../Rule30/ForwardScoutSearch.lean)
throughout. A search walks west on 01, parks on the first other
pair and follows its rays east. At subsequent strobes one temporary
pair at a time flies west from the source, testing for a deeper
contact. A successful search supplies a phase modulo seven. The
read codes are 1 for one, 2 then 1 for zero and 2 then 4 for empty.

1. **Read.** Move the walker by +8 on every west tick and hold on
   east ticks. Check for the requested report. Otherwise take one
   command. A zero or a one with an empty production needs no
   further work. Just advance the slot and read again.
2. **Scan.** For each bit b to append, continue the same pair
   through the remaining symbols to the first empty read. Ignore
   all reports, keep the slot and move the walker at +8 throughout.
3. **Time the write.** Perform exactly one more strict search. Move
   at +8 to the west and +8−D to the east, where the directions
   refer to the pair. On the first write D = 132 + 2b. On all
   subsequent writes D = 116 + 2b.
4. **Return.** Leave the pair idle. Run at +8 until the first return
   to zero. Restart the pair at the current moving source. If more
   bits remain, go to Scan. Otherwise advance the slot and read.

The walker velocities use units of 1/128 of a site per ordinary
tick. Retaining the fraction requires only finite control. Its
integer position moves by at most one cell per tick. The only
position test on this walker is the origin on the last leg.

## Why one more search suffices

These numbers are for the proof. The reader does not compute them.
For n commands consumed and surviving word w, put
Q = 8^(n + |w|) and A = launch(3n, w) + 8^n. Write O for the
initial Queue launch, and s for 0 before the first append or
16 afterwards.

| Stage | Master age in strobes |
| --- | ---: |
| Before adding b | sQ + A |
| Internal empty | (s + 8)Q |
| Extra contact | (s + 16)Q |
| New opening | 128Q + A + (4 + 2b)Q |

The first two rows are related by [successive pops](../../../Rule30/ForwardSoloClock.lean).
Both 8Q and 24Q are odd multiples of 8Q. The strict search from
either therefore takes exactly 8QP east ticks. It can also take
west ticks. The last row follows by appending one digit, which
multiplies Q by eight. The two opening ages differ by DQ.

At the opening let T = P(sQ + A − O). The physical time is T+h,
where h counts the west ticks since the latest restart. The walker
is at 8h. Between this opening and the end of the extra contact at
physical tick C, the walker adds 8 per tick, less D for each of
the 8QP east ticks of that last search. Its final position is

~~~text
8h + 8(C − T − h) − D · 8QP = 8(C − (T + DQP)).
~~~

The [delay bound](../../../Rule30/ForwardSoloScan.lean) gives C < T + DQP.
The first return is therefore exactly T + DQP. The new pair starts
with delay zero. No timer has to measure h, C, Q or the elapsed
time. [Write](../../../Rule30/ForwardSoloWrite.lean) proves the unique
return, [Emit](../../../Rule30/ForwardSoloEmit.lean) iterates it within
one production and [State](../../../Rule30/ForwardSoloState.lean) proves
the complete command invariant. [Track](../../../Rule30/ForwardSoloTrack.lean)
justifies every restart on the physical trajectory.

## Replay

~~~sh
lake build Rule30.ForwardSolo
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_solo.py
python3 -m research forward_solo --rules 1,0 --word 1 --events 4 --verify
~~~

In this run, slot 0 writes a one. Slot 1 then reads that generated
one and writes a zero. The main pair reads the resulting zero and
then the empty tape.

| Slot | Read | Solo tick | [Two-pair tick](../../../docs/queue-readout.svg) |
| ---: | --- | ---: | ---: |
| 0 | One | 2,313 | 35,081 |
| 1 | One | 293,135 | 293,135 |
| 0 | Zero | 2,357,522 | 2,357,522 |
| 1 | Empty | 3,143,956 | 3,143,956 |

The [replay](forward_solo.py) uses the original Rule 30 row for
all 1,268,130 sampled pairs, including header and scout readings.
The native check recomputes those readings independently. The
event limit applies only to the example. The theorem has no time
or tape bound.
