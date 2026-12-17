# A write returns to a different gate

[Check the mask on a returning bit](https://rule30.computer/#circuits?demo=storage&mode=reread&word=3&state=1&t=9221)

Start the [ruler](../ruler/README.md) with a single defect. Pick **any** digit
i, however far along its unbounded sequence of taps. A gate at that
digit writes two adjacent cells. After any even number of visits,
one of these cells still controls whether the other changes a third
cell. The same timing works for all four independent settings of the
two cells.

The ordinary run needs no interventions. The proof also covers copies
in which just one or both of the gate outputs are changed once. The
copies have the same program and periodic tails.

## Replay

```sh
make orbit_fast
python3 -m research ruler_return 3 --visits 5
python3 -m research ruler_return 3 --compare --visits 4
python3 -m research ruler_return 3 --compare --at 1 --visits 4
```

At digit 3, the one-defect clock visits every 3,072 ticks. The first
gate writes at tick 4. The later gate uses a three-bit window D C B,
in increasing physical order. It writes D XOR (C OR B) one tick later.
The table gives pairs of copies differing only in C at tick 4.

| Read tick | B | First D C B | Second D C B | First output | Second output |
| ---: | ---: | :---: | :---: | ---: | ---: |
| 4 | 0 | 000 | 010 | 0 | 1 |
| 6,148 | 0 | 100 | 110 | 1 | 0 |
| 12,292 | 0 | 000 | 010 | 0 | 1 |
| 4 | 1 | 001 | 011 | 1 | 1 |
| 6,148 | 1 | 101 | 111 | 0 | 0 |
| 12,292 | 1 | 001 | 011 | 1 | 1 |

The old destination D is equal in each comparison. The receiving gate
therefore changes its actual output exactly when B is zero. B alternates
on successive ordinary writes, so both mask values recur.

## What writes C

Use coordinates j = x − t and let j be the address of the activated
digit. B is at j and C at j−1. The incoming trit is 1 for a true flag
and 2 for false. The wire can end at any of twenty alignments r. A
small table gives the delay and polarities for each alignment. At
that delay C becomes its initial value XOR an AND of the incoming
flag and B, up to fixed input and output complements. B is preserved
or complemented as a function of the flag and alignment.

For every alignment the four outputs as flag and B vary have odd
parity. This verifies a nonlinear operation even when C starts at 1.
One fixed ruler has one fixed flag. The local gate proof permits both
trits, including those emitted by the [programmed ruler](../ruler/README.md).

## Why the receiver is clean

Let P = 384·2^i. The entire region to the right of B returns every P
ticks, and B complements after P ticks at **every** intermediate time.
Changing B or C does not alter this property.

Now fix B and compare the two C settings. C remains opposite forever
because it is the rightmost difference. The difference at D therefore
toggles at precisely the ticks at which B is zero. In two consecutive
periods of P ticks, B has exactly P zeros. Since P is even, the
difference at D vanishes after 2P ticks, and again after every multiple
of 2P. The next update sees equal D and opposite C. Its result differs
if and only if the mask B is zero. This argument applies to every digit
of one orbit and every starting visit.

The response is periodic at each chosen location. Its period grows with
the digit. The construction does not yet let the program choose a new
address based on the returned value.

## Proofs

* [RulerLogic.lean](../../../Rule30/RulerLogic.lean) proves the 160 cases for
  the local two-control gate, the right interface for all later visits
  and the evolution of both stored bits. The target toggles every
  two visits exactly when it is the next digit.
* [RulerReturn.lean](../../../Rule30/RulerReturn.lean) proves the actual writes
  in `generated`, the two independent settings in `recurrent`, and the
  single-flip comparison against the original orbit in `single`.

```sh
lake build Rule30.RulerReturn
python3 -m unittest discover -s tests -p 'test_ruler_return.py'
```
