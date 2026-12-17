# A new population addition on every sweep

Choose any three natural numbers a, b, c. On one unmodified
[original-five](../../forward_loom_bobbin/fifo/README.md) physical trajectory the
two operands and the answer keep changing in the following cycle.

| Sweep | First population | Fresh population one sweep later | Answer two sweeps later |
|---|---:|---:|---:|
| 3r | a | b | a+b |
| 3r+1 | b | c | b+c |
| 3r+2 | c | a | c+a |

[Wheel.running](../../../Rule30/BobbinWheelResult.lean) covers every round
r ≥ 2(a+b+c). Each output is a bank of real phase-two heads with
one high at the indicated index. Each high appends X = `01000`.
A low skips. A computation starts on **every** sufficiently late
sweep. The next computation starts while the previous one is still
generating its answer.

[Wheel.physicalAlarm](../../../Rule30/BobbinWheelResult.lean) gives either
this growing trajectory or a complete X return and exhaustion,
followed by a fixed **01 at sites 0 and 1**. The choice comes from
the earlier independent [Weft](../weft/README.md) guard. On rejection
the alarm remains silent. [Wheel.beyond](../../../Rule30/BobbinWheelResult.lean)
puts these computations at unbounded physical times and widths
beyond its last possible report.

## The operands are generated heads

The data prefix consists of five-cell blocks. X, P = `10000`,
Z = `00110` and Y = `00100` print P, Z, Y X and Y respectively
at phase four. Select the fourth cell in **every** block. Their
word of values is one operand, whose population is its number of
highs. There is one high for each Z. The remaining cells include
growing runs of generated Y blocks.

Let d be the number of active blocks X, P, Z. Initially load a
copies of Z, b copies of P and c copies of X, each with two
trailing Y blocks. The [port](../../../Rule30/BobbinWheelPort.lean) uses
a literal pair per trit, with `10` for Z, `01` for P and `00`
for X. Any order of the trits is allowed. The [population law](../../../Rule30/BobbinWheelSpin.lean)
sends the three populations

```text
(number of Z, number of P, number of X) = (m,p,q) → (p,q,m)
```

The data prefix grows from B to B+m blocks. At sweep 3r its length
is (3+r)d blocks. The two next operands have populations p and q.
The current high count returns three sweeps later. The distribution
and the number of available fourth cells change as the queue grows.

## Measuring the answer

As in [Tally](../tally/README.md), the first count uses a list of
test labels with k copies of k for k=1 through d. Its length is
L = d(d+1)/2. The queue has one [rotating group](../../../Rule30/BobbinWheelWindow.lean)
per label followed by one last group. Every group consists of trit
slots for digits 0,1,2,0. On each sweep one of the first three
trits displays Z.

At sweep n put r = floor(n/3), s = n mod 3, H(n) = n+r+12 and
G(n) = (r+3)(2−s). Each group occupies H(n) blocks with its Z
at offset G(n)+r. All addresses below count blocks from the start
of a sweep. The selected cell in block i has raw index 5i+3.

1. Obtain B from the length of the actual queue at sweep n by
   dividing by five and subtracting (L+1)H(n). All B fourth cells
   of the data prefix are selected. Let their population be m.
2. At sweep t=n+1 the j-th label k tests block
   B+jH(t)+G(t)+floor(t/3)+k. The actual group shifted by m blocks,
   so the site is high exactly when m=k. The labels together give
   m highs. Also select all fourth cells of this sweep's data prefix,
   which have population p.
3. At sweep u=n+2 test blocks B+LH(u)+G(u)+floor(u/3)+i
   for i from zero to floor(u/3). The single high lies at i=m+p.

[Wheel.lens and Wheel.physical](../../../Rule30/BobbinWheelPhysical.lean)
tie each operand and result to the complete moving Rule 30 queue
and prove the address calculation. The observer needs the sweep
number, the installed arity and successive queue lengths. The
observer does not need the stored data or their population to locate
the tests. The moving reader and these calculations supply no
signal to the stationary detector.

## Which actions feed back

[Wheel.alternative](../../../Rule30/BobbinWheelRun.lean) permits an arbitrary
replacement of all current data fourth cells in one generated
source tape. A replacement of population k changes the three next
populations to p, q and k. This rotation and the modified growth
rate persist forever. If k ≤ d, the same test groups compute the
new answers, starting with k+p. A second optional replacement at
the next sweep can change the fresh data heads and the selected
relay heads independently. Every such continuation with total at
most floor((n+2)/3) gives that new total at the output.
[Wheel.growthTest](../../../Rule30/BobbinWheelCapacity.lean) shows that for
any nonempty data prefix one sufficiently late replacement can
install an arbitrarily large population. An oversized replacement
can exceed the range of the fixed test bank.

These are tests of the logical source queue. They require no edits
in the ordinary run and give no single-cell implementation on
Rule 30. In particular they distinguish the operand recurrence from
feedback through the later output.

[Wheel.blocked](../../../Rule30/BobbinWheelCapacity.lean) proves that
changing **any set of fourth cells in all relay and output groups**
cannot change the data prefix or its fourth-cell decisions at any
corresponding future sweep. The new sweep dates may differ.
[Wheel.shield](../../../Rule30/BobbinWheelBarrier.lean) gives the stronger
structural reason. Even an arbitrary right suffix cannot change
these earlier lineages as long as all sweep starts remain in phase
four. Any suffix of five-cell blocks with every fifth cell low is
sufficient to preserve this phase forever. Hence a recursive use
of the output to change an earlier operand in this layout would
have to leave that phase. The current population arithmetic alone
does not supply such a path.

## Replay

```sh
lake build Rule30.BobbinWheelResult
python3 -m unittest discover -s tests -p test_bobbin_wheel.py
python3 -m research bobbin_wheel 1 0 2
python3 -m research bobbin_wheel 1 0 2 --overwrite 20
python3 -m research bobbin_wheel 1 0 2 --control 01
```

The replay checks each command from the generated precursor and
separately checks the physical Duet controller. Lean covers the
whole startup, moving parse and stationary alarm. The unedited
first example gives the following overlapping readings.

| Sweep | Start | Data blocks | Pair | Relay heads | Answer |
|---|---:|---:|---|---|---:|
| 18 | 40014 | 27 | 1, 0 | 100000 | 1 |
| 19 | 41409 | 28 | 0, 2 | 000000 | 2 |
| 20 | 42844 | 28 | 2, 1 | 011000 | 3 |
| 21 | 44314 | 30 | 1, 0 | 100000 | 1 |

The single source edit in the second example gives successive
populations 20, 0, 2, 20, 0, 2. The third example accepts and
first empties at command 28218 from the precursor.
