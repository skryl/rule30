# A second Rule 110 gate with three replaceable generated inputs

Given five raw letters A, B, C, D, E, let R denote Rule 110 and write
F = R(A,B,C), G = R(B,C,D), H = R(C,D,E). One finite patch on zero
backgrounds produces all three values, places them in adjacent cells
and computes R(F,G,H). The last four ticks perform an exact Rule 110
gate **for every replacement of those three cells**. No other cell is
changed during the test. The ordinary computation uses no replacements.

| Tick | Sites | Reading |
| ---: | --- | --- |
| 11 | −1 | F |
| 80 | −30, −28, −27 | 1, F, 1 |
| 92,744 | −42,798, −42,796, −42,795 | F, G, H |
| 103,081 | −47,576 through −47,573 | 1011 in spatial order |
| 103,081 | −47,572, −47,571, −47,570 | H, NOT G, NOT F |
| 103,085 | −47,572 | R(F,G,H) |

For input `00010` the three logical operands are `011` and the answer
is one. Assigning `000` instead gives zero. The full intervention table
on `000,001,…,111` is `01110110`, independently of the original word.
A separate comparison flips the actual F at tick 11. It inverts only the
F operand of the gate at tick 103,081, with the prefix and the other two
operands intact.

## Placement

[MovingReelSweep](../sweep/README.md) supplies the incoming result
and the first nine Holly maps. G and H are computed in the register
from literal-controlled maps. A tenth map recodes the three digits.
Two rotations of the nine phases then prepare one of two exits.
The original C and E letters choose the exit and recoding table.

| C and E | Tenth table in order 0 through 7 | 25-cell exit |
| --- | --- | --- |
| Equal | `00765043` | `0x2fac9` |
| Distinct | `00430576` | `0x2df632` |

Each exit supports six input triples. If G is zero then H equals
C XOR E, so the chosen exit covers every reachable triple and either
value of F. The loader needs no evaluations of R on the given input.
Both exits take 15 ticks. The patch occupies sites −150,657 through 56.

The resulting gate has four prefix cells, packed value 13, followed by
the three data cells. Its response to the eight physical encodings of
the logical operands is independent of the eastern exterior. The
western exterior lies outside the four-tick cone. Thus even replacements
outside the six states supported by the chosen exit work.

The circuit handles one neighborhood. The [longer sweep](../sweep/README.md)
computes any finite number of second-layer outputs in Holly. This
particular exit does not yet restore the controller for the next
window. A reusable interface for unbounded depth remains open.

## Checks

- [Raw](../../../Rule30/MovingReelRaw.lean) proves the local gate and all replacements.
- [Outlet](../../../Rule30/MovingReelOutlet.lean) proves the two physical exits.
- [Panel](../../../Rule30/MovingReelPanel.lean) proves that the raw letters always
  choose an applicable exit and gives the exact physical coordinates.
- [Contact](../../../Rule30/MovingReelContact.lean) gives the finite patch,
  `MovingReel.channel` for the early comparison and `MovingReel.contact`
  for the ordinary orbit and the full assignment test.

```sh
lake build Rule30.MovingReelContact
make orbit_fast preload_fast
python3 -m research moving_reel_contact 00010
python3 -m research moving_reel_contact 00010 --flip-first
python3 -m research moving_reel_contact 00010 --assign 000
python3 -m unittest discover -s tests -p 'test_moving_reel_contact.py'
```
