# A recurring NOR on the edge of a growing word

A single ordinary Rule 30 orbit can **shorten its memory in response
to the bits it has just computed**. It also lengthens the memory
again. For every finite payload between the specified exteriors the
width eventually stays above any given bound.

* Every 39 ticks include at least one shortening.
* Every 172 ticks include a physical NOR with output one that causes
  a shortening. The two operands are literal neighboring cells.
* Two-cell extensions occur infinitely often. Among the first N
  ticks their number is at least (N − C)/20 for a seed-dependent C.
* An earlier row is recoverable from any later row, given the elapsed
  time. A shortening absorbs cells into the periodic region without
  losing the ability to recover the input.

There is a separate preparation for a remote read. **One input bit
can change the decision from arbitrarily far inside the initial word.**
Two seeds differing only there have the same boundary trajectory up
through the decision tick. The tail following that bit can be arbitrary.
A second bit chooses between two possible shortening amounts.

The memory size here is the distance between two physical boundaries,
plus a constant. The theorem gives no independent address register.
A remote read is prepared for one encounter. The subsequent visits are
autonomous, but a program for choosing a succession of distant reads
and rewrites is still missing. Universality remains open.

## A remote decision

Choose an integer n ≥ 0 and put T = 42n + 24. A common prefix sets
up a meeting at site −1 at time T. The bit b at initial site T+1
and the following bit c give these results. The suffix after c is
free. Beyond it put one final one, then blanks.

| b,c | Sites 0,1 at T+1 | New boundary | Change in width | First one at 0 |
| --- | --- | ---: | ---: | ---: |
| 0,0 | 1,0 | 1 | −1 | T+1 |
| 0,1 | 1,1 | 2 | −2 | T+1 |
| 1,0 | 0,1 | 0 | 0 | T+2 |
| 1,1 | 0,1 | 0 | 0 | T+2 |

The displayed pair is (NOT b, b OR c). In the 1 branches the second
input is masked. The initial distance from the boundary to b is at
least 2T+2. For n = 1,000 the native replay found the boundary at
−164,478 and b at 42,025, a separation of 206,503 cells. The two
runs first lit site zero at ticks 42,025 and 42,026.

To prepare the common prefix, start with the desired time-T row of
periodic material through site −2, a one at −1 and blanks thereafter.
Undo T ticks, working from right to left at each step. If y is the
later row, the inverse is

```
x(i) = y(i+1) XOR (x(i+1) OR x(i+2)).
```

A matching interval of 24 material bits suffices to recover the
previous material bit independently of the suffix. Thus each
preparation step extends the patch at most 24 sites to the left.
The last one of the prepared prefix lies at −T−1. Leave 2T+1
zeros after it and then place b, c and the chosen continuation.
**No inverse steps or cell edits occur during execution.**

The earliest signal from b travels left through the blank interval.
At T the bit at site zero is still zero, the bit at 1 is b, and
the marker at −1 holds one. This gives the NOR at site zero. If b
is zero, c travels through one more clear channel and controls site 1
on the next tick. If b is one, site 1 becomes one regardless of c.
The word edge cannot move west by more than one site per tick. Its
known final position therefore bounds its earlier positions. The
signal cannot reach the earlier edge before the intended encounter.

[Preparation and same path](../../../Rule30/TideReader.lean) ·
[Stationary first pulse](../../../Rule30/TideReport.lean) ·
[Three choices](../../../Rule30/TideChoice.lean)

## The machine at every tick

The left exterior repeats `110010100010010000010`, read in increasing
site order starting at site zero. The right exterior is blank. The
undisturbed material at time t and site i is bit (10i−t) mod 42 of
`0x3882a6fac39`, counting upward from the low bit. The
[plate proof](../../../Rule30/TidePlate.lean) checks the local recurrence.

Let j be the first disagreement with the material. Let R be the
rightmost one. The finite word runs from j through R+6. Six extra
blanks ensure that j exists, since the material contains no six
successive zeros. R advances one site per tick. The state stores
the age, j, width and packed word with site j at the low end.

1. Prepend the two material bits at j−2 and j−1 to form X.
2. Compute Y = X XOR ((X >> 1) OR (X >> 2)).
3. Starting at j−1 on the new row, count the matching material
   prefix s. The next word is Y >> s, the new boundary j−1+s,
   and the new width the old width plus 2−s.

These rules give the [entire physical row](../../../Rule30/TideMachine.lean)
at every tick. The comparison needs at most 25 cells by the
[inverse synchronization lemma](../../../Rule30/TideUndo.lean). If the
material at j−1, j and j+1 is 101, the actual bit at j is one.
The next bit at j+1 is NOR of the two actual bits at j+1 and j+2.
A zero makes j+1 the new boundary. A one admits a longer prefix and
shortens the word. Changing the first operand alone prevents any
shortening, including those outside these NOR phases, whenever the
unedited row would shorten. This last assertion compares two rows.
[Both can be prepared](../../../Rule30/TideLoad.lean) from finite seeds at an
arbitrary late encounter once the operand is inside the stored word.

## Why the operations keep happening

For intervals without a two-cell extension, twice the width plus a
phase cost between 0 and 15 decreases by at least one each tick.
An extension can increase it by at most 19. The
[frequency bound](../../../Rule30/TideRoute.lean) follows by summation, with
C equal to the initial potential.

To rule out intervals of 39 ticks without a shortening, use a
rank on 42 phases and eight low triples. Each of 336 cases has four
right extensions by two raw bits. On any nonshortening step the
rank strictly decreases, starting no higher than 38.

The NOR bound needs longer prefixes. A binary tree for each phase
reads at most 27 bits after the mismatch. There are 2,070 leaves.
Each leaf either certifies a high NOR or has rank strictly above
every possible successor. The largest rank is 171. Lean checks
the [packed witness](../../../Rule30/TideIndex.lean) in its
[kernel](../../../Rule30/TideCheck.lean). The [rank bound](../../../Rule30/TideRank.lean)
and [physical step](../../../Rule30/TideImage.lean) account for every
unobserved continuation. This yields [recurrence](../../../Rule30/TideNor.lean)
on one infinite orbit.

For [unbounded growth](../../../Rule30/TideGrowth.lean), consider rays i+t.
Every such ray has a power-of-two period because of the blank right
side. The material sampled on any such ray has a factor seven in
its period. If two moving rows ever agreed at equal material phase,
a ray far enough west would forever agree with the material. This
contradicts its power-of-two period. For width at most m there are
only finitely many possible phases of the material and of the
rightmost m rays. A width this small can therefore occur only
finitely often.

## Two different observations

For the ordinary [finite input encoding](../../../Rule30/Tide.lean), a unary
gap followed by a one and the payload sets the initial boundary
strictly east of zero. The [crossing alarm](../../../Rule30/TideAlarm.lean)
compares physical sites −21 and 0 every tick. They first disagree
exactly when the edge first reaches zero. This is a fixed two-site
test with no timeout. The proof does not decide which seeds cross.

The remote reader instead arranges a meeting around the origin.
For that family the detector is a single one at site 0 and the
first report encodes the input bit by its date. Both inputs report.
This is a scheduled data read, with no implication that an arbitrary
source program halts.

## Checks

```sh
make tide_seed orbit_fast
python3 -m research tide --site 85 --payload 10101 --ticks 1024
python3 -m research tide --read 1000 --payload 1101010
python3 tests/tide_certificate.py
python3 -m unittest tests.python.general.test_tide
lake build Rule30.TideChoice
```

The first replay has 161 NOR decisions, 37 high results, 56
shortenings and 565 two-cell extensions. The crossing is at tick
451. The final width is 1,226. The [Python word machine](tide.py)
compares actual light cones at the moving edge and stationary
detector. The [C++ encoder](../../../native/tide_seed.cpp) uses twelve-bit inverse
tables. The [witness generator](../../../tests/tide_certificate.py)
regenerates the finite certificates and compares all packed entries.
None of these programs supplies any Lean proof.
