# A third loop consumes the transfer result

`Rule30.DoubleRelayReturnZero` proves `Two.Realizes` for an eight-label
machine on arbitrary natural inputs in
`Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return`. The first
two loops use [Drift](../drift/README.md). The third loop consumes
the rounded quotient by repeated DECJZ Y. Its zero flag always appears
at the same two physical sites.

The stationary detector reads **1101 at sites 9 through 12**. Every
run of this fixed program halts. The first report has two possible
dates, with no earlier matches.

| Inputs | First tick | Action after cancellation |
| --- | --- | --- |
| X < Y | 512X + 11 | Take last to halt |
| X = Y | 512X + 73 | Take last to halt |
| X > Y | 512X + 73 | Transfer, then consume ⌈(X − Y)/2⌉ units |

## Program

| Label | Instruction | Positive or unconditional exit | Zero exit |
| --- | --- | --- | --- |
| first | DECJZ X | second | last |
| second | DECJZ Y | first | bump |
| last | DECJZ Y | halt | halt |
| bump | INC Y | odd | |
| odd | DECJZ X | even | drain |
| even | DECJZ X | bump | drain |
| drain | DECJZ Y | drain | halt |
| halt | HALT | | |

## Input

Start with the [Split](../split/README.md) board. For a capacity
K ≥ X, add two cells of information.

1. Toggle the bit at −64 − 512X, making a second X head.
2. Put a one at 70 + 1024K + 512Y. This spare Y lane keeps the
   countdown readable even if the western toggle interferes with
   the original bank when X < Y.

Both modifications use linear offsets. K may be fixed across a
batch. The canonical encoding takes K = X. Its patch starts at
−65 − 512X − 2048Y with length 136 + 1536X + 2560Y. The western
period is `10` outwards and the eastern period is `0`. The encoder
takes X and Y as the input word's counts of true and false.

## The returned value

The added western bit is the rightmost discrepancy from an otherwise
identical unedited row. Left permutivity advances that discrepancy
exactly one site east per tick. If X > Y, write D = X − Y. After
cancellation, at tick 512Y + 256q for 0 ≤ q ≤ D, the main eastern head
stores r = D − q and the bank has accumulated ⌈q/2⌉. The western
discrepancy then lies at −64 − 512r − 256q. Its distance to the
station gives the **sum** of the current registers after rounding.
The difference between that sum and the eastern count gives Y.

At q = D the eastern register is zero. Sixteen ticks later the
western discrepancy is at −48 − 256D. It is now the sole marker
for the final loop. A marker at −48 − 256p means Y = ⌈p/2⌉.
The instruction consumes 512 ticks for p ≥ 2, or 256 ticks for p = 1.
At p = 0 the detector fires 57 ticks later.

`observed`, `transfer` and `consume` give full PC and counter readings
from the present row at every active instruction. One capacity and
one search bound at least max(64 + 512X, 512Y + 1) suffice. The reader
finds the western mark by scanning west from −36 for the first
departure from alternation. The distance residue modulo 256 separates
the test, bump, second instruction and final loop. The same stripe
thresholds as in Drift recover the transfer phase. The first loop's
positive-Y states use the two approaching eastern heads.

## Two different causal tests

* **During transfer** a one-cell insertion in the eastern gap decreases
  X and transfers the displaced amount into Y because the western sum
  stays fixed. `Ride.redistribute` proves the alternate active states,
  subsequent countdown and exact alarm. `change` shows that displacing
  2n units increases the entering drain count by n for every positive n.
  At a direct X-zero intervention, `Ride.redirect` also proves the
  physical PC bit at +2 and the addition versus hold on the raw pair at
  +34. After redistribution the raw pair still follows the original
  bank phase. The western sum and eastern head together give the
  altered Y.
* **During drain** the bit at −48 is one exactly for a positive Y.
  One tick later site −47 is one exactly for zero. `Down.intervene`
  proves that toggling the first bit on any positive count gives a
  legal zero state and brings the first report forward to +57.
  `Down.reroute` covers every shorter mark and the corresponding
  sequence of legal remaining Y values.

The first edit changes the length of the last loop but leaves the
absolute report date fixed. The second changes the report date itself.
The western mark originates in a second copy of X in the input.
This is a one-way use of a conserved sum. It leaves open construction
of another independent mark from the new value and unbounded reuse
in a programmable loop.

## Replay

```sh
lake build Rule30.DoubleRelayReturnZero
python3 -m research double_relay_return 10 2 --backend python
python3 -m research double_relay_return 10 2 --edit 2 2 --backend python
python3 -m unittest discover -s tests -p test_double_relay_return.py -v
```

At tick 1536 the unedited state is even with (6, 1). The edit at
physical site 1556 gives even with (2, 5). The original enters drain
with Y = 4 on tick 3088. The alternate enters with Y = 6 on tick
2064. Both first report on tick 5193.
