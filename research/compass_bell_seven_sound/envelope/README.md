# A break inside the marked command

The four-cell [Sound](../overview/README.md) oscillator can
break **during the actual marked Queue command**. For every command
up to and including the first mark, the following tests agree.

* The command starts with a one in the marked phase.
* The Queue reports a mark at this command.
* The oscillator first loses phase strictly between this command's
  starting and ending ticks.
* The four cells show `0010` at some tick of the command's half-open
  interval.

The same statement covers every command on the perpetual negative
trajectory. The receiver observes every tick. A comparison with
command boundaries is a theorem about the timing. The stationary
detector itself just looks at sites −3 through 0.

## Which table is running

Start with a marked cyclic tag table. Replace **only** its marked
appendant with the seven bits `1000000`. The first mark and every
tape and phase up to it are unchanged. The reason is that a zero at
the marked phase never writes anything. This equivalence holds for
all inputs, including runs with no mark. The physical Queue clock
loads the modified table. Its actual strobe period can change, and
the command reading the marked one now writes seven bits. The source
histories may diverge after that command.

Let `P` be the loaded clock's strobe period and `T` the physical
starting tick of the first marked command, at index `k`. If the tape
there is `1w`, put `L = 3k + 3(1+|w|)`. The absolute launch rank
is at most `2^L`, so `T ≤ P·2^L`. Appending `1000000` alone adds
at least `4096·2^L` strobes to the next rank. The [Current
receiver](../current/README.md) therefore reaches
every station `j` from 0 through `T` before this command ends.

```text
T < 130 T + 961 + 1677 j < start(k+1)
```

At the central station the middle expression is the first tick
showing `0010`. It replaces an expected `0011`. The other stations
end at absolute sites `−533j` on the same row. A separate diagnostic
changes one cell at tick `T`, the occupied tap of the first marked
launch. This invalidates every marked moving parse on that row and
preserves all the oscillator phases forever.

## A nonregular family

Use the [Tide](../../watch_head_canal/tide/README.md) inputs with the single
change to phase 3 above. The strobe period becomes `2^35` and
the marked command starts at `128·Tide.time`. The direct formula
`Extended.spelled` uses the neutral prefix and remaining length for
timing and alignment. The entire actual input enters through its
initial Queue launch rank.

For any number `d` of complete halving passes, the two active bodies
`U^(3s) D U^s E` and `U^(2s) D U^(2s) E` with `s=2^d` still have
the same length and multiset. The first reaches a generated mark.
The second writes forever and leaves the oscillator in phase. On
the first run the number of stations that break during that single
command exceeds the number of commands leading up to it. The full
promise for all positive `s` has no regular separator, even with
`s` restricted to any specified positive modulus.

For example, for prefix `010`, maximum depth three and the usual
neutral padding, four equal-length positive inputs first mark after
577, 647, 773 and 1,011 commands. In the first example the start,
first break and end ticks have 1,799, 1,806 and 1,820 binary digits.

## General paired calibration

The more general theorem applies to any marked table with a supplied
pair of opposite source histories. It needs the positive first mark
at index `k` strictly past its original tape length, with all previous
commands live and unmarked. The negative must keep running unmarked.
Its input length is unrestricted. Both inputs share one receiver,
time, alignment, table and finite interval. Their raw launch ranks
can be in either order.

The alignment is always available. Let `g` be the absolute difference
of the initial launch ranks. If `2^(3k+1)` divided `g`, the two ranks
would agree through the end marker of the positive word. The Queue
comparison theorem would make the words equal. Factoring out the
power of two in `g` gives a stride for which the rank difference is
an odd multiple of the selected tap's half-period. The clock's paired
alignment then supplies opposite values on that tap. Every site
strictly west of it agrees at the appointment.

This construction takes the candidate mark and the history
certificates as hypotheses. The Tide case supplies them by proof
using closed timing formulas. The receiver uses a single appointment
and a large precomputed western strip. Finding the first mark of an
arbitrary computation without an appointment remains open.

## Checking

Import `Rule30.CompassBellApertureSevenSoundLatePair` and open
`Rule30.Watched.Control.Seven.Edge.Sound`. The general statements
are `Envelope.equivalent`, `Envelope.Late.paired`, `timed` and
`quiet`. The precise command intervals and the raw transition
witnesses are in `Envelope.Pair.during`, `command` and `moving`.
For Tide use `Extended.works`, `ordinal`, `live`, `unbounded` and
`inseparable`.

The executable checks both calibration orders, the source histories
through the marked command, and the launch and delivery arithmetic.
Lean certifies the actual physical trajectories.

```sh
python -m research compass_bell_aperture_seven_sound_envelope 010 3
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_envelope.py'
```
