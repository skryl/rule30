# All-tick detection for the stationary trit

`Rule30.DoubleTapeThreeSync` extends the [stationary trit](../three/README.md)
with a fixed contiguous detector and a synchronized instruction library.
For any sequence `p` of ternary maps and initial state `q`, let `q₀=q` and
`qₙ₊₁=p(n)(qₙ)`. On its single Rule 30 input row, for **every** tick `t`,

```text
bell(z) fires at t   iff   some n has t = 3232 n and qₙ = z.
```

This is `Three.Sync.exact_time`. The detector begins at site −407 and
has 407, 417 or 427 cells for state 0, 1 or 2 respectively. Its location
and word are independent of the script and input state. `Sync.simulation`
implements the repository's `Simulation` interface, and `Sync.correct`
equates a source visit with eventual detection. The source has a single
mutable trit and a read-only sequence of maps. It still needs a supply of
instructions. `Sync.periodic` gives an ultimately periodic left half-line
for ultimately periodic instructions.

## Why no false positives occur

1. Each primitive card contains a long period-101 background. Comparing
   seven sites in the overlap of two candidate cards forces a separation
   divisible by 101. The proof compares to the following genuine card
   for the short interval near the next return.
2. The only remaining candidates before the next 404-tick return are at
   offsets 101, 202 and 303. `Drive.offset` excludes them by short exact
   observations of the traveling marker. Two unusually slow collisions
   use intermediate stride certificates. `Live.clock` gives exact return
   times for any of the three cards. `Live.detect` further selects the
   state by appending its spatial word.
3. `Drive.future` proves that site −407 becomes site −3 after 404 ticks.
   The seam OR follows the background for four complete periods, so
   the accumulated XOR vanishes. Key 1 alone has site −3 low. Prepending
   a single zero to the detector for key 0 selects successive keys 0, 1.
4. Each synchronized map takes eight keys. In the complete library of
   27 words the pair 0, 1 occurs only at instruction starts, including
   across joins. The fixed detector now tests instruction boundaries.

`Sync.finite` needs just two extra keys after a finite program, even
when observing the final boundary. It allows arbitrary exterior cells.
The Python check tests the full stationary word at every tick.

```python
from research.double_tape.three_sync.double_tape_three_sync import CYCLE, hits, patch

x = patch([(1, 2, 0), (2, 1, 0), (2, 0, 2)], 0)
assert hits(x, 0, 3*CYCLE) == [0, 3*CYCLE]
```

```sh
lake build Rule30.DoubleTapeThreeSync
python3 -m unittest discover -s tests -p test_double_tape_three_sync.py
```
