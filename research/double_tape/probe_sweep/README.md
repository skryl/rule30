# Two counters observed one bit at a time

One moving head can replace the strip snapshots and tap locations
in the [positive two-counter protocol](../probe_duo/README.md).
The head receives a stream of individual bits from the fixed,
unedited Rule 30 orbit. One visit is 256 ticks. At visit t, ray j
is physical site 256t+j.

The program and timing remain external. Between operations the
observer retains a program label and two field widths k and l,
equivalently the capacities R = 8·2^k and C = R·2^l. It does
not retain X or Y. It needs unbounded timers during an operation,
including a temporary measured date which contains enough
information to recover both counters. This is an externally
clocked reading of one orbit. It leaves open an autonomous
controller and stationary halting detector.

## How the head reads

Put W = 2C. A full zero at this enlarged precision has an easy
geometric description on the positive seed. The low three-bit
register must be zero. Starting from ray −7, each cell westward
through the first ray changed by a C-visit advance must be blank.
The changing ray depends on W and lies among the first 256W cells.

1. Check the three low-register bits on rays −3, −4 and −6 at
   offsets 0, W and 3W. All three must be high.
2. From ray −7 west, read one ray every W visits. At each such
   ray read again C visits later. A high first bit rejects the
   zero test. Two low bits continue the search. A low first bit
   followed by a high bit accepts.
3. Return to ray −3. The full sweep occupies
   L = W·(256W+262) visits, including slack for the return.

The comparison scanner has three outcomes, pending, accept and
reject. The first changing ray always toggles and every ray above
it repeats after C visits. Consecutive samples at the start of
a pair are W visits apart, preserving the phase being tested.
The head changes ray by at most one per visit, including the
return. This is a bound relative to the eastbound ray frame.
The observer can travel east faster than a physical Rule 30 signal.

Start a sweep every L+1 visits, for W candidate phases in order.
The extra visit advances exactly one phase. Record the first
successful index q. Remaining sample times can be ignored, but
their full duration still elapses. No table of tap positions or
earlier rows enters the observer.

## How one measurement drives an instruction

For a debit, begin measuring immediately. For an increment, spend
W visits and then apply the stride, one for X or R for Y, before
measuring. In either case the same measurement supplies every
decision needed for the instruction.

| Question | Answer from q |
| --- | --- |
| Is X zero? | q mod R = 0 |
| Is Y zero? | d = 0 or C < d + R, with d = q mod C |
| Is the additional high bit set? | 0 < q ≤ C |
| How long is the enlarged zero wait? | q |

Use the ordinary positive debit or expansion timings from the
two-counter protocol. The sweeps add exactly W·L visits per
operation. This is a multiple of W, preserving both fields even
when that operation enlarges one. Counting travel, an operation
takes at most 9C + (2C)²·(512C+262) visits. The accumulated
bound has degree seven in the input magnitudes plus the number
of instructions.

`Watch` stores the label and two widths. `respond` takes the
instruction and an arbitrary single-bit stream. The only required
prefix has length W·(L+1). No absolute time, visit number, or
Rule 30 row is passed to this function. The runner uses the date
only to supply physical bits. A finite number of external timers
suffices for the candidate index, sweep position, offsets, and
time remaining. The timers require growing external memory.

## Checking the large dates

The five operations from (7,1) finish at visit 1,700,330,392.
The replay uses 1,076 single-bit observations. For each requested
ray the simulator finds an exact return of the entire suffix from
that ray eastward by advancing the actual Rule 30 rule. A suffix
determines its own future in this frame. The largest return used
in the example is 128 visits. The independent cone check verifies
each return and the requested bits at their reduced dates. It
does not evolve a full cone out to the final date.

```sh
lake build Rule30.DoubleTapeProbeSweepReader
make orbit_fast
python3 -B -m research double_tape_probe_sweep --confirm
python3 -B -m unittest discover -s tests -p test_double_tape_probe_sweep.py
```

The Lean namespace ends in `Counter.Drive.Octet.Mirror.Duo.Sweep`.
`track.speed` proves the head bound. `respond.prefix` and
`respond.room` show that the relevant stream prefix fits inside
the instruction. `runReader.correct` links that interface to
`simulate`. `extent` bounds the elapsed time.
