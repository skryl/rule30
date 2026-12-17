# One Rule 110 update along a Rule 30 orbit

[Scan one row](https://rule30.computer/#circuits?demo=growth&mode=scan110&t=236) · [Simulation checklist](https://rule30.computer/#proof?route=simulation)

A seven-cell station scans a bitstream in overlapping triples. For every
triple A, B, C an actual Rule 30 cell emits the local Rule 110 answer.
The station then stores B and C for the next triple. A third cell holds
the next input bit S. This repeats for any length on one autonomous orbit.

The answer cells occupy a **spacetime line**. They are nine sites apart
and fifteen ticks apart. A second sweep would have to recover these
values and feed them back in the right order. A proof for one update
does not give a Rule 110 simulation for arbitrary time or an intrinsic
halt alarm. Rule 30 universality remains open.

The [folded scan](../scan_fold/README.md) extends the output
to both ends of an infinite logical row. [Atlas](../../forward_loom/atlas/README.md)
synchronizes any finite interval at the cost of very long waits.

## Coordinates

Let `w` be a stream indexed from zero. At round k, J = −9k and T = 15k.
A, B, C, S are the bits of w at k through k+3 in that order. Pack the
station as `64*A + 8*B + C`, least significant bit first.

| Tick | Sites | Physical values |
| --- | --- | --- |
| T | J+6, J+3, J | A, B, C |
| T | J−24 through J−1 | Command `7234849 XOR S` |
| T+11 | J−1 | Bit `4*A + 2*B + C` of 110 |
| T+12 | J−12 through J−7 | Guard word `59 XOR S` |
| T+15 | J−3, J−6, J−9 | B, C, S |

The guard protects future commands independently of all data to their
east. Both B and C are genuine physical inputs. Changing either site
without any adjustment of the other cells gives the corresponding
new answer and shifted pair.

## Run it

```sh
python -m research forward_loom_braid_scan 1001110100110101
python -m unittest discover -s tests -p 'test_forward_loom_braid_scan.py'
```

The example emits `0110111011111` at ticks 11, 26, 41 and so on.
The replay uses the fastest available runner. It verifies every command,
station and guard on the sampled Rule 30 orbit.

```python
from research.forward_loom_braid.scan.forward_loom_braid_scan import board, replay
seed = board("1001110100110101", east="1001", right="101")
print(replay("1001110100110101", flip=(3, "b")))
print(replay("00110", ["feed", "scan"]))
```

The ordinary board uses no intervention. The optional diagnostic
`flip=(k, port)` changes just one of the input sites at round k.

For n emissions give n+3 input bits. The first three occupy sites 0
through 6. For the remaining n bits, begin with y = 0 and apply
`y = _evolve((y << 24) | (7234849 ^ int(s)), 15)` in input order.
Use `preload(word(y, 24*n), 15*n, (0,), "auto")` as the initial strip
at −24n through −1. The two exteriors are arbitrary. Passing
`target` to `board` prepends that desired western continuation before
inversion. It appears immediately west of the final station at tick 15n.

## Four compatible commands

Each base command is XORed with S. All have the same width, duration and
displacement. Every operation leaves S as the new low pin.

| Mode | Base | New pair |
| --- | ---: | --- |
| scan | 7234849 | B, C. A separate cell emits Rule 110(A, B, C) at T+11. |
| feed | 8124574 | Rule 110(A, B, C), C |
| count | 10231380 | When C is zero, increment the two-bit number AB modulo four. |
| half | 10180782 | When C is zero, complement A and keep B. |

When C is one, count produces `(A AND NOT B, 1)` and half produces
`(NOT A OR B, 0)`. The guard for half is `54 XOR S`.

A feed followed by a scan computes
`Rule110(Rule110(A,B,C), C, S)` at T+26, J−10. This is a real reuse of
a computed result. The second operation lacks the two other neighboring
**computed** values needed for a second full Rule 110 update.

## Proof map

The modules `Rule30/ForwardLoomBraidScan*.lean` use namespace
`Rule30.ForwardLoom.Braid.Scan`.

- `Gate` checks the commands for every eastern continuation. `Shift`
  gives the physical coordinates, arbitrary edits and reset.
- `Series` proves arbitrary successive operations. `Period` covers finite
  patches and eventually periodic commands.
- `Row` proves `fullRow`, which gives the entire one-sided line
  on a single orbit. An eventually periodic input admits an eventually
  periodic west, with period potentially dependent on the stream.
- `Patch` proves `interval` and `survivors` for any finite interval of one
  Rule 110 step, with arbitrary exterior beyond sites −24n through 6.
- `Count` proves the feed-and-reread example and indefinite retention of
  both initial bits on the same periodic counting plan.
