# Trio · three physical inputs and two saved bits

An eleven-cell station reads three bits, computes one of 88 truth tables
and regenerates in 27 ticks, 17 cells west. At the intermediate tick
two independent cells feed the next station. Either cell can change a
later read. With fixed controls only the first is a function of the old
data. The second is a preloaded control bit.

## Follow one station

Count sites from its origin J. Encode the state A, B, C as the integer
`400 + 1024*A + 64*B + C`, with bit zero on the west. A and B are
at offsets 10 and 6. C is at offset 0. The three inputs can be varied
independently without changing the western controls or eastern exterior.

| Tick | Physical cells | What happens |
| --- | --- | --- |
| 0 | J+10, J+6, J | The inputs A, B, C enter a three-input gate. |
| 15 | J+1, J−7 | The answer D and an independent control P occupy a nine-cell Braid packet. |
| 27 | J−7, J−11, J−17 | The new station contains D, P and a fresh control S. Its offset 8 is high. |
| 42 | J−16 | The next gate computes a function of D, P and S. |

The truth number m uses bit `4*A+2*B+C`. For example, 1 selects NOR,
127 selects NAND, 202 selects B when A is high and C otherwise, and
232 selects majority. The first 22-cell command is `COMMAND[m] XOR P`.
The second is `2333109 XOR S`. Both are supplied by one initial western
tape. No edits occur during an ordinary replay.

## Replay and check causality

```sh
python -m research forward_loom_braid_trio --finish 001
python -m unittest discover -s tests -p 'test_forward_loom_braid_trio.py'
```

The replay samples the actual orbit with the fastest available runner.
It checks the command and full station at each boundary. The following
diagnostic changes just one intermediate cell. No other input or
command is adjusted.

```python
from research.forward_loom_braid.trio.forward_loom_braid_trio import replay
modes = [(1, 0, 0), (202, 1, 1)]
print(replay("000", modes).final)                    # (0, 1, 1)
print(replay("000", modes, flip=(0, "side")).final) # (1, 1, 1)
```

At tick 15 the side pin is at −7. At tick 27 it is at −11 while the
answer occupies −7. At tick 42 the multiplexer reads the relocated pin.

## What Lean establishes

The modules beginning `Rule30/ForwardLoomBraidTrio` prove the following
in namespace `Rule30.ForwardLoom.Braid.Trio`.

- `Lanes`, `Table`, `Checks` verify bit-parallel Rule 30 computation
  against scalar cones. All 88 read tables have separate protection
  checks for the future controls and cover every eastern continuation.
- `Turn` and `Pins` prove the physical round, edits to any input and
  simultaneous replacement of both intermediate cells. The theorem
  `reread` follows those two cells into the next gate.
- `Series` and `Period` iterate any instruction stream on one orbit.
  A finite n-round patch needs only sites −44n through 10. An eventually
  periodic stream admits an eventually periodic western tail independent
  of all three initial bits and the entire eastern exterior. The period
  can depend on the stream.
- `Exit` delivers a chosen final answer to the stationary Intake writer
  after any fixed number of rounds. Its gap theorem starts at arrival.
  Six rounds of `(1,0,0)` on `000` with `finish=(1,1,"001")` give a
  gap at tick 21 before arrival at tick 177. The first post-arrival gap
  starts at tick 391. A first-answer flip removes that later gap and
  gives two writer emissions.

The incoming P and S streams are chosen at initialization. Two edited
cells surviving reset does not yet give two independent dynamically
computed writes on the autonomous orbit. The head moves, and delivery
uses a preselected exit round. A growing queue and a globally quiet
intrinsic halt detector for the universal source remain open.
