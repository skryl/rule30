# A stationary five-way arithmetic return

A packet on physical sites 0 through 7 enters a selector, which can
be any of the 32 yes/no functions on the five packet labels. The
selector's physical output drives an arbitrary-width conditional
subtraction. A 39-tick reader converts the written leading digit and
the final borrow into another packet **at the same eight sites**.
The next selector reads this packet directly.

`Rule30.TwoFiveWrittenOrbit` imports the full proof. The names below
are in `Rule30.Two.Feedback.Five.Written`.

## Arithmetic and timing

Write B = 4^(k+1). The ordinary input is L + B D with 0 ≤ L < B
and 0 ≤ D < 4. The physical input L + 4 B D inserts one zero digit
below D. With selector output b, the decrement is 1−b. A borrow
reaches D exactly when L = 0 and b = 0. The spacer leaves the
leading digit and wrap flag of the ordinary subtraction unchanged.
The five possible pairs have distinct labels.

| Packet label | Eight cells, low site first as low bit | Written digit | Final borrow |
|---|---|---|---|
| 0 | 78 | 1 | 0 |
| 1 | 238 | 3 | 1 |
| 2 | 26 | 2 | 0 |
| 3 | 50 | 3 | 0 |
| 4 | 178 | 0 | 0 |

`Operand.quotient` proves the ordinary arithmetic. `Operand.send`
relates the same pair to the actual written physical quantity.
`Operand.execute` admits any five-state `Device` as a continuation.

The selector takes 132 ticks and uses 190 rays. A delay of
461 + 12928 n − 8 k ticks offsets the drift. The compiler increases
the countdown n only as needed to keep this nonnegative. The
subtraction takes 5989 + 129280 n + 8 k ticks. At its end, sites
18 through 26 carry a nine-cell word. Three fixed turns, 135577,
140453 and 140453, read it in 39 ticks. For each pass the total
time and width both equal T = 6621 + 142208 n. In particular, k
from 0 through 57 fits the shortest T.

## Repetition and causal checks

* `Pass.execute` supports every sequence of widths, operands and
  selectors. One lower tape works for all five initial packets.
  `Pass.periodic` gives an ultimately periodic left tail for any
  ultimately periodic sequence of passes. Sites 8 and above can
  start blank.
* With D = 1, at tick T−39 the borrow at site 18 and the high bit
  at site 21 are both zero. The low bit at site 24 is live.
  `Pass.sensitive` flips just that bit and obtains the opposite
  packet choice. `Pass.reissue` proves a separate intervention.
  Setting the three bits at sites 19 through 21 to 3, 0, 5, 7 or 2
  selects labels 0 through 4 respectively, leaving the next
  arithmetic operation intact. Setting them to 1 is transparent.
* `Pass.constant` alternates between packets 0 and 4 forever on
  an ultimately periodic input. Here L = 0, D = 1 and the selector
  accepts label 4. No interventions are needed. `Pass.lasting`
  proves that flipping only site 24 once, 39 ticks before any
  return, reverses every later phase. Subsequent physical
  subtractions write different quantities. This remains true if
  the widths and countdowns vary from pass to pass.

The choice controls a real borrow through an arbitrarily long
operand. A fixed pass has at most two successors (`Pass.range`).
The full five-way readout does not preserve five independent
choices through one fixed subtraction. The lower tape supplies
fresh operands, and only the packet is reused. A self-updating
pair of unbounded magnitudes remains open.

## Replay

Run `lake build Rule30.TwoFiveWrittenOrbit` and
`python3 -m unittest discover -s tests -p test_two_five_pass.py -v`.
The longer raw checks require `orbit_fast` and `preload_fast`.
`python3 -m research two_five_pass` samples four physical returns with one
low-bit intervention. The Python tape compiler takes the list of
passes alone, and each longer list extends the earlier suffix.
The replay measures every written digit in a single Rule 30 cone.
