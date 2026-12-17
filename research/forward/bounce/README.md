# Reading Queue with simultaneous moving sensors

Two pairs of adjacent cells and a walker that detects its own
return to the origin suffice to read the [original Queue](../../compass_queue/overview/README.md)
for any cyclic tag program and finite input. **All three advance
on the same physical clock.** They recognize the empty tape and a
one at a designated instruction, including after arbitrary writes.

The [earlier two-pair observer](../duet/README.md) allowed the two
views to be arbitrarily far apart in time. Here both read *only
the current row*. There is no measurement of the starting patch,
calibration table, growing timer, or comparison with an earlier row.
One proof invariant covers all command lengths.

Two external resources remain. Each pair can ask a regular question
about the current right half-row, whose extent is unbounded. The
walker has unbounded range and can test equality to the origin.
A fixed local halting pattern remains open.

[Lean correctness](../../../Rule30/ForwardBounce.lean) ·
[Physical contacts](../../../Rule30/ForwardBouncePhysical.lean) ·
[Bells](../../../Rule30/ForwardBounceBell.lean) ·
[Timing](../../../Rule30/ForwardBounceClock.lean) ·
[Replay](forward_bounce.py)

## What the observer does

At tick t, ray r means site t+r. The program header of width d
sets a fixed strobe every P ticks, with P at least 32. Load the
finite program table from the header before the first strobe.
At that strobe both pairs are on rays −3 and −2.

For one search, follow the current rays until the right bit is
one. Follow 01 to the left at one site per tick. At the first
other pair, select the left site on 11 and the right otherwise.
Now follow those rays to the right. Signal on the first later
strobe when all the ones at or right of the selected site fit in
d+4 consecutive sites. Keep a phase modulo seven from the start
of each search. Rearm from the pair's actual arrival rays.

| First signal phase | Second signal phase | Read |
| --- | --- | --- |
| 1 | No second search | One |
| 2 | 1 | Zero |
| 2 | 4 | Empty |

The rear pair begins immediately. It uses the decoder until it
first reads empty, ringing a bell at that instant. Thereafter it
rings on every single search. It never stops searching, even
during a front read or a walker return.

The front pair follows its rays while the walker is in motion.
Initially the walker leaves zero at strobe one. Move +16 per
strobe through the first bell, then −16 through the second, then
+16 until returning to zero. Only this last leg tests the origin.
A movement of v sites per strobe uses |v| unit steps followed
by rest. Thus the walker too has physical speed at most one.

On return, the front begins a read. A zero advances the slot.
A one appends the entry in the current slot, one bit at a time,
then advances the slot. Only a front read can trigger an alarm.
The marked-one test applies before the append, even if the entry
is empty.

For each bit b to append, take the following trip from zero.

| End of leg | Displacement per strobe |
| --- | --- |
| Next bell | +16 |
| Following bell | −10 on zero, −11 on one |
| Third bell | 0 |
| First subsequent return to zero | +16 |

The next trip or read begins immediately upon return. No numerical
bell index or strobe count is used.

## Why the timing works

Measure the master age T in strobes. At elapsed strobe t this is
T = S+t with S = 1+body(input). The Queue body consists of
little-endian octal digits 4 for zero and 6 for one.
At command n with word w define the proof quantities

~~~
U = 8^n
Q = U · 8^length(w)
A = U · (body(w)+2)
~~~

Here 0 < A ≤ 2Q. The initial rear opening is A = S+1.
The front invariant is **T = 16Q+A**.

The physical record theorem gives an exact search gap equal
to the largest power of two dividing T. At an opening A for a
one, that gap is 8U. For zero the first gap is 2U, the second
8U. Both cases end at the opening for the surviving tape with
U multiplied by eight and Q unchanged. Empty gives gaps 2U
then 4U, arriving at 8Q. These statements also hold after
shifting the opening by 16Q, which preserves every valuation
used by the decoder. The shifted empty read ends at 24Q.

Write Q₀ for the initial Q. The first rear bell is therefore at
8Q₀. From any power of two the next search doubles the age, so
the later bells occur at 16Q₀, 32Q₀, 64Q₀ and so on. At the second
bell the walker's position is −16(S+1). The first return is at
16Q₀+S+1, exactly the required first front opening.

After a pop, let A stand for the survivor opening. Starting from
16Q+A, the next three bells occur at 32Q, 64Q and 128Q. After
the third the walker is at

~~~
16(16Q−A) − (10+b)32Q = −16(A+(4+2b)Q).
~~~

Returning to zero puts the front at 128Q+A+(4+2b)Q. Appending
b adds (4+2b)Q to A and changes Q to 8Q. The front invariant
therefore holds again, with the next bell still ahead. The first
contact depth can only stay the same or increase on append,
so the waiting pair can resume from the rays it already occupies.

## Reproduce

~~~bash
python3 -m research forward_bounce --rules 1,0 --word 1 --events 4 --verify
python3 -m unittest discover -s tests -p 'test_forward_bounce.py'
~~~

The example reads one, one, zero and empty at ticks 35,072,
293,120, 2,357,504 and 3,143,936. Both pairs share one simulation
strip. The direct replay separately checks all 16,361 raw samples
and the contact bands on one unedited Rule 30 light cone.
The event limit applies only to the replay. The Lean theorems
`ordinary` and `marked` have no deadline.
