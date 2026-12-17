# A returning lap selects between two growing counts

A cycle of [unit transfers](../split/README.md) now addresses two
additional amounts A and B. Each can start at any natural number.
Every 512 ticks one of them gains a unit, with the other amount
unchanged. Both can grow without a bound. The circuit compares
the parities it has just written and uses the answer in another gate.

The representation uses **two moving endpoints and two parity cells**.
Both endpoints move outwards every tick, independently of the address.
The address chooses which parity to write. Every second operation
both amounts have grown by one. The choice changes the order of
the two updates. Only the parity cells participate in the logic
below. The circuit has no branch on the full size of either amount.

## Watch a choice

```sh
make orbit_fast
python3 -m research watch_head_balances 2 5
python3 -m research watch_head_balances 2 5 --flip
python3 -m unittest discover -s tests -p test_watch_head_balances.py
```

The first 512 ticks prepare the counted operations. These two runs
use the same initial row. The second command makes one diagnostic
change at tick 186, site 5,805. The first run has no intervention.

| Tick | Ordinary A, B | Next address | Edited A, B | Next address |
| ---: | --- | --- | --- | --- |
| 512 | 2, 5 | A | 2, 5 | B |
| 1,024 | 3, 5 | B | 2, 6 | A |
| 1,536 | 3, 6 | A | 3, 6 | B |
| 2,048 | 4, 6 | B | 3, 7 | A |
| 2,560 | 4, 7 | A | 4, 7 | B |

The address is the value of a physical lap bit written at tick 7.
It has that value again at tick 186, then at 512. The edit changes
that last value. Both data bits and the comparison cell U are
identical at 512. The extra scratch W can differ.

## The two amounts

Use site zero as a common origin. Call the position of the leftmost
one L. Write J for the position of the rightmost one minus five. The
two distances are −L and J. Their associated parity cells are at J−14
and J−15, respectively.

A direct initial row for A, B uses L = −1024(A+1) and J = 1024(B+1).
Place a one at L and the following circuit at J−17 through J+5 in
increasing site order. The interval between them is arbitrary.
Both exteriors are zero.

```text
W U b a Q 000000000000 111111
```

Here a and b are the parities, Q selects A for zero or B for one,
and U and W can hold either value. A decoder searches a known finite
window for the extreme ones. The input radius plus elapsed ticks is
always enough. For each amount, with distance D and parity p, read

```text
m = max(0, floor((D − 1024) / 1024))
amount = m + ((m mod 2) XOR p).
```

At an even boundary the distance gives the amount exactly. Halfway
between even boundaries two values are possible at each distance.
The actual parity chooses between them. This is why a change of the
lap bit can select different increments with the same motion of the
endpoints. The [whole-row invariant](../../../Rule30/WatchHeadBalancesRows.lean)
also permits starting at this intermediate phase.

Both amounts can be changed independently at **any** boundary in
separate comparison runs.

* Add n to A by setting one site 1024n positions farther left and
  replacing its parity at J−14. These are the only sites needed.
* Add positive n to B by placing a copy of the circuit 1024n farther
  right with B's new parity. Only previously blank sites are used.
  Every older cell is preserved, including the old circuit.
* At any even boundary a single change to Q chooses the other next
  operation with all remaining cells unmodified.

The [proof](../../../Rule30/WatchHeadBalancesIndependent.lean) allows
unrestricted intervening data throughout. The ordinary machine
uses no such changes.

## What actually runs

The six ones are a 16-tick header for the four-bit transfer with total
15. The upper transfer moves one unit per launch, reverses at zero,
then reverses at the other end. Every 32 launches, and only then,
the scan reaches Q. The upper trajectory holds for **every** lower
payload. The count update starts at such an arrival, with the circuit
moving one site to the right per tick.

Here is the 512-tick transition in ray coordinates. The right side
of each expression uses the registers at the start of the interval.

```text
Q' = NOT Q
a' = a XOR (NOT Q)
b' = b XOR Q
U' = U XOR (Q OR [a = b])
W' = W XOR (if Q then a OR b else NOT (U XOR (a AND b)))
```

Starting with Q = 0, the first interval writes a and the second
writes b while retaining the new a. The third interval XORs equality
of those two written bits into U. Separately adding one to either
input reverses this XOR action, including on later comparisons.
After four intervals the first four registers return. W has been
XORed with `NOT (Q XOR a XOR b)`. This repeats every 2,048 ticks.

The optional initial 512-tick operation uses the inverse of the
five-bit table, with both endpoints one interval closer to zero.
The [lead-in proof](../../../Rule30/WatchHeadBalancesStart.lean) verifies
every stage of the diagnostic choice shown above.

## Verification and limits

Import [WatchHeadBalancesDecode](../../../Rule30/WatchHeadBalancesDecode.lean).
The namespace is `Rule30.HeadBalances`.

| Modules | Results |
| --- | --- |
| [Balances](../../../Rule30/WatchHeadBalances.lean), [Lap](../../../Rule30/WatchHeadBalancesLap.lean) | `Port.step`, `Port.lap`, `Port.balances` and `Port.when` check the circuit and returning transfer. |
| [Edit](../../../Rule30/WatchHeadBalancesEdit.lean), [Start](../../../Rule30/WatchHeadBalancesStart.lean) | `Port.again`, `Port.select`, `ordinary`, `lap_write`, `answered`, `choice` |
| [Count](../../../Rule30/WatchHeadBalancesCount.lean), [Rows](../../../Rule30/WatchHeadBalancesRows.lean) | `amount_eq`, `Counts.grow`, `simulation`, `unbounded`, `transfer_repeats` |
| [Independent](../../../Rule30/WatchHeadBalancesIndependent.lean), [Use](../../../Rule30/WatchHeadBalancesUse.lean) | `Holds.addA`, `Holds.addB`, `Holds.address`, `Holds.sensitive`, `Holds.read_again`, `Holds.stored` |
| [Decode](../../../Rule30/WatchHeadBalancesDecode.lean) | `complete` and `start_decoded` recover all fields on every counted launch. |

The [tests](../../../tests/python/watch_head/test_watch_head_balances.py) check all 32 register
settings and all 32 one-site choices with the native runner. They
also check independent amount extensions, arbitrary interior data
and a 64-operation run. The two unary distances supply the growth,
and the five-bit decision process is periodic. No independently
selectable decrement, general zero test or universal simulation
is established.
