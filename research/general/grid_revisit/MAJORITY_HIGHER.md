# Timed arithmetic on digits of one unbounded count

A single row starts with independent input bits. Rule 30 forms their weighted
sum, brings two or three bits of its quotient into contact with another bit
of the same sum, and writes both arithmetic results and carry bits.
A second orbit with one deliberate edit shows which later writes depend on
that contact. The ordinary computation has no edits.

Write `m` for the weighted sum, `i = m // 4`, and `b = bit(m, which)`,
where the chosen input position is 0 or 1. The ordinary output options are

* A full adder on `i[0]`, `i[1]` and `b` with two copies of the sum bit
  and one carry bit.
* A three-bit increment by `b` with both intervening carries. This adds
  `b` to the low three bits of `i`, modulo eight.

The first selector is [Crystal's digit route](../../bobbin/relay/TWENTY_THREE_CRYSTAL_DIGIT.md).
For any input it gives `i` full 48-tick pulses followed by the terminal
mark for `b`. The new 27-ray panel returns to its initial word after four
pulses. The 31-ray panel returns after eight. Consequently the end of the
new panel already carries `i // 4` complete 192-tick blocks or `i // 8`
complete 384-tick blocks before the final group. This is a prefix guarantee.
A further reusable counter with a standard terminal mark after the addition
has yet to be shown.

## Locating the cells

For weights `w` let `L` be the number of inputs, `W` the sum of the weights,
and take `(d,h)` equal to `(498,783)` for bit zero or `(486,759)` for bit one.
The panel begins at ray
`n = 754 + 534L + 152W + h`. The reference tick is
`t = 484 + 360L + 96W + d + 48i`. A cell below at offsets `(a,r)`
means the literal bit at tick `t+a` and ordinary site `t+a-(n+r)`.
Both sides outside the finite initial interval from `1-n-panel_width`
through 0 are blank. Each input bit occurs once at a separate site.
The panel geometry is independent of the supplied bits.

| Panel | Tick offset | Ray offset | Raw bit |
| --- | ---: | ---: | --- |
| Full adder, word `0x681b1f3` | 102 | 11 | NOT b |
| | 104 | 13 | sum |
| | 108 | 19 | sum again |
| | 113 | 26 | carry |
| Increment, word `0x1e584af3` | 99 | 5 | NOT b |
| | 109 | 20 | output bit 0 |
| | 110 | 24 | NOT (b AND i[0]) |
| | 111 | 26 | output bit 1 |
| | 112 | 28 | b AND i[0] AND i[1] |
| | 113 | 30 | output bit 2 |

Replacing the first listed bit on either panel with `NOT v` makes every
listed later result equal the result for `v` in place of `b`. Flipping
the incrementer's second carry flips output bit 2 one tick later, in every
case. These are statements about live writes on the same material.
The sampling time depends on the data. This does not by itself give a
fixed-site halt detector, a general increment of an unbounded counter, or a
universality proof.

## Verification and replay

`GridRevisitMajorityHigherBand` proves transport for whole groups and
open-boundary propagation. `HigherAdder` and `HigherRipple` verify the
two panels. `HigherBoard` and `HigherOrbit` link them to raw weighted
literals. The Lean theorem names are
`Rule30.Grid.Revisit.Majority.Higher.Board.add` and
`Rule30.Grid.Revisit.Majority.Higher.Board.increment`.

Run the example below from the repository root. The default weights read
a five-bit unsigned integer. The first probe records the unedited value
immediately before the diagnostic flip.

```sh
python -m research.general.grid_revisit.grid_revisit_majority_higher 29
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_higher.py'
```
