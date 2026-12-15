Three heads on a single Bell row
=================================

Fix any marked cyclic tag table and Bell payload z. The controller
sees one cell under each head, can move a head left or right on
the current row, and can carry all heads one cell to the right
while advancing one tick. No position or time test is supplied.
No earlier row is read again. The heads start at rays -2, 6, 6.
They can separate arbitrarily far. There is no fixed bound on the
number of horizontal moves between two ticks.

A local origin
--------------

At every tick the rightmost mismatch between a row and its
143-cell shift is ray 6. This holds initially because bits 6
and 149 differ and the upper word is periodic from 7 onward.
The right-moving local rule is
  X'(i) = X(i) XOR (X(i+1) OR X(i+2)).
It preserves the rightmost mismatch exactly. Thus a head anywhere
at ray i >= 6 can recognize 6 by checking its present bit against
the bit 143 places to the right and returning. A ten-cell window
also suffices at strobes by finite enumeration.

The probe rests at ray -2, which is 1 at every strobe. The second
head retains the current record as a distance d from ray 6. The
third holds a signed timer X as its distance from 6 and one sign
bit. Both distances are stored by the positions of the heads.
Unit changes and zero tests use just local readings and moves.

To measure a new blank record, move the probe left from -2 while
moving the second head towards 6 until either the probe sees its
first 1 or the second head reaches 6. If the probe gets there
first or they tie, retrace both heads together to restore the
old record. If the second head arrives first and the probe still
reads zero, continue the probe alone to its first 1. Retrace both
together to retain the new record. On the way back the first
probe 1 is the source. To start a fresh sequence return the record
head to 6 and take the current depth.

Every 32 ticks form one strobe. At absolute strobe s>0 the first
lower 1 is at tap v2(s), strictly deeper for larger valuations.
The next strict record therefore occurs at s+lowbit(s). Rays
7 through 11 encode s modulo 13. A colour jump of +1 or -1
between successive records selects a Bell digit. Keep the second
record of such a pair, as in Bell Duet.

Shift and timing
----------------

Use the Bell Duet notation c=13+26z, C the smallest power of two
strictly greater than c, Q=64^k where k is the end slot, and H=CQ.
Set R=64H. The master strobe when reading instruction j on tape w
is R+s, where s=launch(j,w)+64^j <= H and k=j+length(w).
The variables in that equation are proof annotations. The reader
retains only the slots modulo the table size and their parities.

Initially start at the ordinary first strobe, of absolute index
s0=launch(0,w)+1. Scan the original tape to the delayed terminal
(c+1)Q by successive pops without performing the appendants.
Take extra(z) further records to H and five to R/2. Compute extra
before the input by counting the updates u:=u+lowbit(u) from
c+1 to C. Add one to the timer per strobe all the way from s0 to
R/2, subtract one per strobe on the next record interval to R,
and add one per strobe until the timer reaches zero. The elapsed
times give X=-s0 at R, so this stops at exactly R+s0.

For 0<s<=H the valuations of R+s and s agree. Colours differ by
the constant R modulo 13, determined by the end parity. Thus all
the same pops work from shifted positions, and emptiness is still
a single colour test after subtracting that offset. To sample
the original display take the even remainder
  wtime = -32(R+64^j) modulo 26.
It depends only on the two parities. By the upper 26-tick period,
ray 15 at that delay is the original head, and ray 9 one tick later
is the ordinary marked NOR. Finish the first strobe before testing
the next record. All three heads change time together.

To append one bit at the end after a pop, write R+y for the
surviving delayed row. Let a be the existing Bell charge at the
end slot and e=0 on an empty survivor or a+13 otherwise.
Set M=64(63c-a)-e. The Bell gain is Delta=M Q/64, with k>0.

* From R+y, reread the surviving digits without appending through
  R+(c+1)Q. Take extra(z) more records to R+H and six to 2R.
  Add one to the timer per strobe over this whole interval.
  It now holds R-y.
* On the next record interval, 2R to 4R, subtract one on the
  first 4096C+M strobes of every fixed cycle of length 8192C.
  This uses at most one unit per strobe since 0<M<4032C.
  The interval has 128CQ strobes, exactly Q/64 cycles. It
  subtracts R+Delta and leaves X=-(y+Delta).
* Hold through the next four records to 64R. Then add one per
  strobe until zero. This lands at 64R+y+Delta, the new shifted
  delayed row with R'=64R and the appended tape.

Advance the end slot, clear the empty-survivor flag and repeat for
any additional bits. No append leaves the shifted clock unchanged.
Induction over the source instructions proves the marked cell
test at every visit without a deadline.

The receiver only uses one row at a time. It does use unbounded
head separations, effectively two external counters, and it knows
the fixed table. This remains external selection of a literal
signal. Neither a direct local alarm nor Rule 30 universality
follows from this protocol.
