# A predetermined one-cell path for the eight-rule compilers

For **each fixed cyclic tag table** there is a computable path independent
of the input. On one ordinary Rule 30 evolution, sample one bit every
\(P\) ticks at the prescribed site. Keep one Boolean and the strobe number
modulo three. The monitor reports arbitrarily late on every halting input
and never on any nonhalting input. This includes both full eight-rule CM2
compilers. The program, initial counters and instructions are all in the
initial patch. Both tails are blank. There are no edits or restarts.

The Lean statements are
[Serial.cm2 and Serial.twinCM](../../../Rule30/TrackPairReadSerial.lean).
For the general cyclic tag statement see `Serial.resultAt`.
The clock never reads the queue, looks for a command boundary, requests
a tap calibration, stores a previous row, or consults a previous sample to
choose a site. It schedules trials of **all** finite strings. It can jump
between distant sites. This remains a moving, externally addressed
observation under the fixed-site criterion in issue 9. The one-bit bound
applies to the monitor, with the absolute clock and site function supplied.

## An exact two-photograph test

Write \(B([])=0\), \(B(b::w)=4+2b+8B(w)\), taking the earliest symbol as
the low octal digit. The initial row is the moving stream at phase
\(1+B(w)\). A strobe advances one phase. At a putative opening of level
\(j\), compare the rows after \(3·2^j\) and \(7·2^j\) strobes. The rows use
coordinates relative to the right-moving frame. Compare offsets
\(-3,-4,\ldots,-2-8P·2^j\), keeping the first nonzero pair.
Genuine openings give `11` for a one, `01` for a zero and `10` for empty.

The key statement covers **every** starting phase \(s\), even between
commands. [TrackPairRead.arbitrary](../../../Rule30/TrackPairReadOff.lean) proves

\[
   \mathrm{pair}=10 \quad\Longleftrightarrow\quad
   s=2^j(8m+1) \text{ for some natural } m .
\]

The rightmost difference of the two photos is the level \(j+2\) tap.
A first `10` must be there. Everything strictly between it and the source
is blank, which characterizes divisibility of the first photo's phase
by \(2^{j+2}\). The high at that tap specifies an odd quotient.
This also proves the reverse implication. The reader never computes
the tap's position.

## Removing the command-time assumption

For a string \(h\) of proposed deleted symbols, let \(v\) be the
concatenation of the appendants produced by the ones in \(h\), using
every symbol to advance the phase. Computing \(v\) requires a fixed table
and one pass over \(h\). The actual initial word \(w\) is unavailable to
this computation. Put \(N=|h|\), \(H=8^N\). Skip an oversized output
\(|v|>N\). Otherwise use \(M=N-|v|\) and schedule the two photos at
\(P(D+3H)\) and \(P(D+7H)\), where

\[
   D=H-1-B(h)+8^M B(v).
\]

The all-phase test gives `10` precisely when
\(B(w)+8^M B(v)=B(h)+8Hk\) for some natural \(k\). The first \(M\)
digits force the same prefix in \(w\) and \(h\). On the remaining suffix,
overlap of two nonempty words is impossible. Their low digits sum to
8, 10 or 12 modulo 16, while a single code starts with 4 or 6 modulo
16. Every suffix code is even. The long-input case is covered as well.
The bounds on the remaining codes force \(k=0\). Thus

\[
   \mathrm{trial}(h) \quad\Longleftrightarrow\quad h=w\,v.
\]

See [align](../../../Rule30/TrackPairReadAlgebra.lean) and
[verified](../../../Rule30/TrackPairReadTrial.lean). Stripping the first symbol
turns this equation into the same equation on the successor queue.
Every real halting history solves it. Conversely every solution reaches
the empty queue by step \(N\), possibly earlier because the equation
can have an extra suffix after an early halt. The shortest successful
trial gives exactly the first halting step. The theorem `bound` has
both directions for every finite bound.

## One bit per strobe

Every word \(z\) names a trial by deleting its leading zeros and the first
one. Thus every proposal is repeated arbitrarily late. Mark \(z\) as a
low-bit-first binary number with a high terminator. For pair position
\(i\), starting at zero, allocate the slot

\[
 e=16(P+1)8^{|z|}\mathrm{mark}(z)+i,\qquad L=4^e .
\]

The slots for each label are disjoint and consecutive. At a strobe number
\(u\) in a slot, \(e=\lfloor\log_2\lfloor u/3\rfloor/2\rfloor\).
[Serial.valid](../../../Rule30/TrackPairReadSlots.lean) recovers the label
arithmetically. For \(i=0\), send a marker by reading the always-high
source at strobe \(3L\). Read the second photograph before the first,
at the following strobe numbers.

| Event | Original date \(d\) in strobes | Replayed date \(u\) | \(u\bmod 3\) |
|---|---|---|---|
| Marker | — | \(3L\) in the first slot | 0 |
| B | \(D+7H\) | \(d+(7-d\bmod 3)L\) | 1 |
| A | \(D+3H\) | \(d+(11-d\bmod 3)L\) | 2 |

At either data date use site \(Pu-3-i\). The moving stream repeats on
that ray under these shifts, by [Serial.same](../../../Rule30/TrackPairReadPosition.lean).
Choose a ray strictly ahead of the rightmost one at all other strobes.
`Serial.high` classifies every possible high. No genuine launch dates
or external marker pulses are provided. No simultaneous observations
are needed.

On a high, report if the previous high had residue 0 and the current
one has residue 2. Then store whether the current residue is 0. Zeros
leave the register alone. The first high after a marker is of type A
exactly for a winning `10`. Reading B first rejects `11` ties.
[process and recover](../../../Rule30/TrackPairReadReport.lean) exclude
cross-trial matches and give both implications at every cutoff.

## Reading one cell on every ordinary tick

[Four.cm2 and Four.twinCM](../../../Rule30/TrackPairReadPlain.lean) remove
the separate clock and the phase wire from the monitor. The arithmetic
*path* still uses the ordinary tick. It is fixed before the input is
chosen. At the original data ticks it gives the original site. In
between, it visits either the rightmost occupied ray or its adjacent
blank ray. These are genuine bits of the same orbit at the given tick.

For each three-phase sample `x`, read the corresponding nine cells in
time order, one per tick. The data cell is fourth. Additional zeros
pad the time up to the next group.

| Strobe modulo three | Readings in the group |
|---|---|
| 0 | `001x00100` |
| 1 | `100x10000` |
| 2 | `010x10000` |

The reader starts in state 1, accounting for the first three bits of
the first group before time zero. There is no query at negative time.
It receives no address or date. A single transition emits the alarm.

| Current state | Read 0 | Read 1 |
|---|---|---|
| 0 | 0 | 1 |
| 1 | 1 | 2 |
| 2 | 3 | 0 |
| 3 | 0 | 1 and report |

[Four.coincidence](../../../Rule30/TrackPairReadFour.lean) proves that an alarm
on tick `t` occurs exactly when `t=P·u` and the original monitor
reports on strobe `u`. This holds for every possible sample stream.
Every report coincides with a high on the data cell. The reader is still
external. Nothing in this theorem moves the alarm to a stationary site.

## Cost and checks

The address can be expensive. Already the first scheduled marker is
at strobe \(3·4^{16(P+1)}\). A bounded record of silence proves nothing.
The direct decoder processes a proposed word of length \(O(\log\log u)\)
for a fixed table. [Wide.cm2 and Wide.twinCM](../../../Rule30/TrackPairReadClock.lean) prove the
same halt theorem using an explicit arithmetic address. The matching
[Python calculation](track_pair_read_clock.py) uses a constant
number of operations **for a fixed table** under a word model counting
products, quotients, shifts, bit length and Boolean operations on
clock-sized integers as unit cost. Python has growing bit cost.
The operation count is a property of the formula under that model.
Lean proves equality of the site functions and both implications of the
halting test.

The address isolates the low-first proposal with a high terminator and
XOR with its predecessor. In parallel, geometric masks select all high
symbols of each phase. Multiplying the packed rule lengths by a geometric
sum gives all prefix lengths. A rectangular array compares each prefix
with each possible output offset. Only matching entries retain the
chunk payload. The first remainder sets the row radix to one. The
second substitutes eight for the column radix. [The packed result](../../../Rule30/TrackPairReadArithmetic.lean)
therefore equals the table output of the original one-pass transducer,
including rejection of oversized outputs.

Run from the repository root with the normal Lean dependencies available.

```sh
lake build Rule30.TrackPairReadPlain
make orbit_fast
python -m unittest tests.python.track_pair_read.test_track_pair_read tests.python.track_pair_read.test_track_pair_read_serial tests.python.track_pair_read.test_track_pair_read_four -v
```

The raw tests use the original finite photograph dates. An explicit
periodicity theorem justifies the later reads. Direct tests of the address
function include the large absolute dates and nearby inactive strobes.
The experiments do not evolve Rule 30 through the full serial calendar.

## A shorter schedule

[Short.timed](../../../Rule30/TrackPairReadShortResult.lean) gives an exclusive
ordinary-tick deadline. For every cyclic tag table and word, a report
before the following tick is equivalent to reaching the empty queue
within \(n\) cyclic tag deletions, including zero.

\[
    T(n)=4608\,P(P+1)\,256^{n+1}.
\]

This bound counts steps of the compiled cyclic tag system. A single
counter instruction may require many such steps. `Short.cm2` and
`Short.twinCM` prove the unbounded equivalence for both compilers. For
any finite cutoff, a halting run reports again after the cutoff. A
nonhalting run has no reports. Both statements use the prescribed
initial state of the reader at tick zero.

[Short.retime](../../../Rule30/TrackPairReadRetiming.lean) is the key to the
improvement. The first nonzero pair lies at or before the level
\(3N+2\) tap because the two photos disagree there. Each observation
through that tap repeats after \(8H\) strobes, where \(H=8^N\).
The two samples at each depth can therefore be postponed independently
by any multiples of \(8H\). Deeper cells may change. They can never
affect which pair is first. No tap location is needed to set the dates.

Keep the same label and slot index \(e\). Use \(L=16^{|z|+1}\).
The new marker is at \(9eL\) in the first slot. For either photo
with original date \(d\), use

\[
   u=(9e+c-(d\bmod 3))L+d,
   \qquad c_B=4,\quad c_A=8 .
\]

This reads B first and preserves the three residue classes. Every label
of length \(m\) fits in the strobe interval
\([2304(P+1)256^m,4608(P+1)256^m)\). A trial of length \(n\)
has a label of length \(n+1\), and every label of length at most
\(n+1\) names a trial of length at most \(n\). This gives both directions
of the deadline test.

The [new clock](track_pair_read_short.py) has a fixed operation count
for each program if arithmetic on its largest integers costs one step.
The packed calculation can now use cubically many bits in the bit length
of the tick. The previous clock has a better word-size bound. The four
states and the ordinary-tick input convention are identical for both.

```sh
lake build Rule30.TrackPairReadShortResult
python -m unittest tests.python.track_pair_read.test_track_pair_read_short -v
```

The last test evolves the entire required moving strip of two Rule 30
rows for 2,497,152 consecutive ticks each, without a time skip. On the
one-rule table with empty appendant, the empty input gives one report
at tick 2,497,120. The input `1` stays silent throughout this first
trial. It halts after one deletion, so a later trial must report.

## Keeping the arithmetic within clock-sized words

Let \(m\) denote the fixed number of rules and \(a\) the longest rule.
For a proposal with \(N\) bits, the packer has pitch
\(r=(4(N+1)(a+1)+4)N\). For \(N>0\) a conservative bit budget is

\[
  W(N)=4r(N+1)(m+1).
\]

There are \(N\) rows and \(N\) columns with \(r\) bits per row.
Expanding a mask for every \(m\)-th row uses at most \(rmN+1\) bits
before the phase shift by less than \(rm\). The packed symbols and
lengths occupy \(rN\) bits each, the products for the prefix sums at
most \(2rN\), and the row-by-column broadcasts at most \(r(N+1)\).
These quantities fit the displayed budget, including a spare bit
for carries. An empty proposal returns immediately.

[Wide.atTime](../../../Rule30/TrackPairReadBudget.lean) proves
\(2W(N)\le\lfloor\log_2 u\rfloor\) on the original clock, with
logarithm of zero defined as zero. Even the fixed table contributes
to this bound. The period dominates the length of the header.
All nonconstant powers in the calculation are binary shifts.

For a shorter wait that keeps this word bound, use
[Stretch](../../../Rule30/TrackPairReadStretchResult.lean). For each short
strobe \(u\), set \(x=\lfloor\log_2\lfloor u/(2304(P+1))\rfloor\rfloor\)
and \(b=\lfloor x/4\rfloor-\lfloor x/8\rfloor\). The new date is

\[
  E(u)=3\cdot 2^{\lfloor\log_2 u\rfloor+4+W(b)}+u.
\]

The leading two bits identify a possible date. Subtract their value,
check the exponent on the remainder, then call the short address
function. On all invalid dates read a blank exterior site. No shift
by the recomputed exponent is necessary for the check.
[Stretch.space](../../../Rule30/TrackPairReadStretchSize.lean) proves the
word estimate, and [Stretch.unchanged](../../../Rule30/TrackPairReadStretchData.lean)
proves equality of the alarm decisions at the new dates. The raw
photos need agree only through their first nonzero pair.

A report occurs before \(P E(T(n)/P)\) iff the source halts within
\(n\) cyclic tag deletions. For a fixed table the logarithm of this
deadline is cubic in \(n+1\). The path still jumps, and the clock and
its arithmetic remain external. The cost convention for one operation
is the same as for the original path.

```sh
lake build Rule30.TrackPairReadStretchResult
python -m unittest tests.python.track_pair_read.test_track_pair_read_stretch -v
```
