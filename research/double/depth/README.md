# Reading both counters at arbitrary precision

The [30-ray port](../port/README.md) keeps the phase and the two low
bits of each signed amount on every command. Two blank-tail encodings
extend that port. Both recover the mask and the current state from
ordinary Rule 30 cells at a command boundary. Neither reader takes
the initial state, the mask, a clock value or a list of zero dates.

* At **fixed precision** `k+2`, a bounded window following the right
  edge gives B and C modulo `4·2^k` for all time. The same window
  tolerates arbitrary data to its left throughout the run.
* For **exact signed values**, one finite word ending at the rightmost
  one suffices. Its left end must include the full patch. Any amount
  of leading zero padding is harmless. Reading B and C gives both
  individual zero tests and their conjunction.
* For **exact zero flags**, a bounded moving suffix and one bit of
  memory suffice. With an alternating left exterior the reader can
  instead sample a single stationary cell and retain no memory.

These are external arithmetic readers. The underlying command still
has its [32-command drift](../../../Rule30/DoublePortMaskState.lean). The
readers do not feed a branch back into Rule 30.

## One increasing sequence of periods

The right edge advances one cell per tick. Follow it and label the
port rays 0 through 29 in increasing site order. A bit at ray `i`
updates by XOR with the OR of rays `i+1` and `i+2`. Thus every
right section evolves independently of the cells below it.

Start with A zero and B divisible by four. The 30-ray word repeats
after 4,096 ticks. Six [physical taps](../../../Rule30/DoublePortCheckpoint.lean)
identify the next return of A and B modulo four to zero within
63 commands. They are rays 12, 9 and 3 at launch, ray 6 at tick 19,
ray 4 at tick 10 and ray 1 at tick 14. All six must be zero.

Extend this returning section one ray at a time. For a current period
P, the next ray either returns after P or complements after P. On a
return we can store one bit. On a complement we double the period
and initialize the ray to zero. Three consecutive doublings are
impossible, so each bit in the [record](../../../Rule30/DoublePortRecord.lean)
costs at most three cells. A final one terminates the data and gives
the whole initial patch a black left edge.

To [measure the age](../../../Rule30/DoublePortAlign.lean) after the first
return, compare the current row with its own P-tick future. The
rightmost difference is the next doubling ray. Its current bit says
whether to advance by P to restore its initial zero. Then double P
and repeat. This reads successive bits of the time to alignment.
The same procedure works past the record on initially blank cells.
It uses the observed row and its evolution. There is no bank of
precomputed reference rows for possible elapsed times.

## Arbitrary modular inputs

Let `W = 4·2^k`. The [coordinate theorem](../../../Rule30/DoublePortReach.lean)
represents any phase and two amounts modulo W uniquely by an initial
`(A,B,C) = (0,0,c)`, with `0 ≤ c < W`, and an age below `16W`
commands. Starting with the phase fixes the age modulo 16. Each full
turn subtracts 15 from B, which is invertible modulo W. The resulting
age fixes the required C offset.

Record the 16 mask bits and c in low-bit-first order. The
[seed theorem](../../../Rule30/DoublePortDepth.lean) reads any requested
precision large enough to contain c, even if the same seed is
inspected at several precisions. For independent inputs, prepare
the seed at its assigned age. [Every subsequent command](../../../Rule30/DoublePortLoad.lean)
then gives the requested residues. The [locality proof](../../../Rule30/DoublePortLocal.lean)
needs only the 30 header cells and at most `3(19+k) + 8192·2^k`
cells immediately below them, with blank cells above the header.

## Signed inputs and the role of extent

Move at most 63 commands back to an aligned state. Store the mask
and the two [self-delimiting signed fields](../../../Rule30/DoublePortSignedWord.lean)
B/4 and C. The default mask has a one-bit abbreviation. Evolve to
the requested start. Each later command increases the patch width
by 128 cells. If the observed patch includes N cells below ray zero,
then the total age from the aligned state is below
`64·2^(1+floor(log2(N div 8192)))` commands, using `log2(0)=0`.
This [bound](../../../Rule30/DoublePortSigned.lean) selects enough doublings
to remove all age ambiguity, even with excess padding. The 32-command
drift then recovers the signed state in at most 31 individual steps.
[Signed.recovered and Signed.reports](../../../Rule30/DoublePortLive.lean)
prove the finite-word and zero-test statements.

Can the signed reader just sample moving cells until it has seen
enough? [Signed.no_local_joint](../../../Rule30/DoublePortLive.lean) rules
this out on this family. At the joint-zero start any terminating
sequence of adaptive queries has a lowest ray. The whole suffix
above that bound returns after a positive multiple of 64 commands,
when both signed values have changed. The same queries would give
the same answer. This obstruction concerns moving observations
without a patch bound. Stationary detectors are a separate case.

## What can be read without a patch bound?

On the **same signed installation**, [probe](../../../Rule30/DoublePortProbe.lean)
reads low digits from a suffix of the current row. A trial with room
for h message bits succeeds exactly when the complete signed fields
fit. The trial needs at most `3(h+1)+8192·2^k` rays below the port.
The first success certifies the record size independently of k and
the command date. Increasing the precision now certifies any nonzero
linear combination `iB+jC`, since a nonzero integer eventually has a
nonzero residue. Such a search runs forever on a true zero.

There is a sharp [classification for zero](../../../Rule30/DoublePortLinear.lean).
Finite moving observations can certify `iB+jC=0` on every positive
instance **if and only if** `30i+16j=0`. For nonzero drift, the
joint-zero start and a later return of the observed suffix require
opposite answers. When drift cancels, the six taps and the signed
fields recover the exact integer value, even if it is unbounded over
inputs. For example `weigh` computes `8B−15C` by taking the aligned
pair back the measured number of commands to the next checkpoint.
Any omitted 64-command blocks contribute zero to that difference.

```python
from research.double.counter.double_counter import State
from research.double.depth.double_depth import install, evolve, probe, weigh

w = evolve(install(State(0, 4, 4)), 64*257)
assert len(w) == 32948
assert probe(w[-64:], 6) == State(15, 20, 131)  # both amounts modulo 256
assert weigh(w[-64:]) == -13                    # exact signed 8B−15C
```

The Python readers stop early when all required rays fit and return
`None` if the observed window is too short. The 64-cell suffix in
this example is specific to the data and precision.

## A one-bit solution for zero flags

The [short signed reader](../../../Rule30/DoublePortCutoff.lean) extracts the
aligned amounts and chooses the least k with
`32·2^k > max(B,C)+1`. Its age measurement is exact before the
first possible wrap at `D = 64·2^k` commands from the aligned state.
At age D both registers are already below −1 because each block of
64 commands subtracts 60 from B and 32 from C. Thus a moving suffix
of input-dependent size recovers both signed values through the
first observation of two negative amounts. Later the same reader
can report an earlier state.

One option is to [retain one bit](../../../Rule30/DoublePortLatch.lean).
Begin with it clear. On each command, read the suffix, report the
zero flags and set the bit if both amounts are negative. Once set,
report zero forever. Neither amount ever increases. The
`Signed.report_exact` theorem proves both flags at every command.
The recurrence obstruction above rules out zero retained bits under
this same restriction to moving observations.

The [stationary alternative](../../../Rule30/DoublePortStation.lean) uses one
ordinary Rule 30 cell at site zero to suppress every alias. Let b be
the number of commands from the aligned state to the input. Set
`L = 64·(D−b)` ticks. Arrange the following initial row.

1. Alternate zeros and ones from the far left through a one at −L.
2. Leave zeros through +L.
3. Place the signed patch far enough right that all needed moving
   rays start strictly beyond +L. For h message bits allow
   `3(h+1)+8192·2^k` cells below the port.

The [timer proof](../../../Rule30/DoublePortTimer.lean) works for any even
delay L. The alternating region advances two sites every two ticks
into a blank interval. The light cone through tick L keeps the
right continuation out of this calculation. Site zero is low before
tick L and goes permanently high at L when the entire left ray is
alternating. This remains true for **arbitrary data beyond +L**.
The moving port is likewise independent of everything to its left.

At any command boundary `Station.answer` reads both flags from these
two observations without history. If site zero is high, both flags
are off. Otherwise the suffix gives the current state exactly.
The spacing uses the magnitude bound and the alignment offset. No
individual zero dates enter the preparation. The stationary bit
does not distinguish B from C on its own. Combining it with the
moving observation still requires an external reader.

```python
from research.double.counter.double_counter import State
from research.double.depth.double_depth import station, snapshot, sense
from research.general.orbits.orbits import sample

row = station(State(0, 0, 1))
p = row.start + len(row.data) - 1
windows = [(64*n, j, width) for n in (1, 65)
           for j, width in ((0, 1), (p+64*n-63, 64))]
_, (a, w, b, v) = sample(row, windows)
assert snapshot(w).tag() == snapshot(v).tag() == 3
assert sense(w, int(a)) == 3
assert sense(v, int(b)) == 0
```

## An independent write at the station

Place three independent bits g, p and q at sites `−2d`, `2d+1`
and `2d+2`, with `d>0` and a blank interval between the two sides.
The [collision proof](../../../Rule30/DoublePortTimerGate.lean) allows arbitrary
exteriors. At tick `2d`, sites 0 through 2 hold g, p and `p OR q`.
One tick later site 1 holds `g XOR (p OR q)`. Flipping the western
input exchanges OR and NOR of the eastern pair.

The [combined row](../../../Rule30/DoublePortStationGate.lean) uses `2d=L−10`.
The three inputs can vary independently while every command still
sees the original stationary bit and both zero flags. For g=0 the
stripe ends two sites earlier and reaches site −2 by tick `2d`.
The [nine-tick reset](../../../Rule30/Plan/Pinned.lean) forces site zero
high by tick `2d+9`, in time for the next command. The extra write
uses site zero and its two neighbors on the right. Its inputs are
independent data, and its result does not steer the signed counters.

The [finite encoders](../../../Rule30/DoublePortStationEncoding.lean) accept
the existing binary `Double.input` with the full table, phase and
signed pair. The controlled variant prefixes g, p and q in that
order. The sequential observer has blank tails. Both station layouts
use the same alternating left period and blank right period for every
input.

## Replay

```sh
lake build Rule30.DoublePortLinear Rule30.DoublePortStationEncoding
python3 -m unittest discover -s tests -p test_double_depth.py
python3 -m research double_depth 0 0 1 --rounds 1
python3 -m research double_depth 15 -8 -3 --rounds 80
python3 -m research double_depth 0 0 52 --mask 10555 --precision 4 --rounds 1027
```

The first example gives A=15, B=C=0 and flags 3. The second gives
A=15, B=−83, C=−41. The last gives A=13, B=62, C=50 modulo 64.
The [Python replay](double_depth.py) packs temporal columns into
integers when placing or reading permanent bits. Column periods can
grow exponentially with message length. The default limit of 2²⁷
bits per column is a memory safeguard. Some inputs require a larger
`--limit` even when the spatial patch itself is small.
