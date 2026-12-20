# A same-site update and a persistent control bit

A single switch at site 13 does two things. Its XNOR with a hidden
bit comes back to that site after 47 ticks. With a zero in that
hidden slot, the switch also controls the timing of an entire
[relay](../relay/README.md) reading arbitrarily many subsequent
symbols. **Both settings launch the relay.** One reaches every
passage 17 ticks earlier than the other.

The timing difference lets us see all 16 Boolean functions of one
control input A and each successive stored bit B at fixed cells.
The control persists alongside an arbitrary input stream. The
present construction has no instruction that changes the control
again according to a computed result. The stream is installed in
advance. Universality and a physical halt signal remain open.

## Setup

The [ordinary installation](../../../Rule30/HiddenFollowReturnInput.lean)
uses a 44-cell header starting at site 0. Only site 13 changes with A.
The 78 cells immediately to the west hold the leading bit C. Farther
west, every 78 cells hold another independent symbol B₀, B₁, …
A finite word has the same period-26 left background and zero right
background for all inputs. Rule 30 runs unchanged.

The [65-cell return proof](../../../Rule30/HiddenFollowReturn.lean)
needs only the cells from −34 through 30. It allows arbitrary
continuations on both sides. Write U = A XNOR C.

| Ordinary tick | Physical site | Bit |
| ---: | ---: | --- |
| 0 | 13 | A |
| 10 | 9 | U |
| 13 | 10 | ¬U |
| 37 | 10 | ¬U |
| 47 | 13 | U |

The equal readings at site 10 can have intervening changes. A single
XNOR return does not give an indefinitely reusable stationary register.
The same local calculation is available at gate 7 of every passage
of the [fixed cycle](LOOP.md). There the ordinary address is high.
Trying the other address on that trajectory is a separate diagnostic.

## A phase bit that survives indefinitely

Now set C = 0. The [two routes](../../../Rule30/HiddenFollowReturnBranch.lean)
enter the standard relay on the remaining tape at moving ray −78.
A = 0 gets there at tick 69. A = 1 gets there at tick 86. At every
subsequent passage n the moving ray is −78 − 78n. Add 68n ticks
to either starting date. The same observations work at every depth
and on every choice of the remaining data.

The [early-route proof](../../../Rule30/HiddenFollowReturnPhase.lean)
checks all continuations above a 109-cell prefix. The short route
has already reached relay phase 48 at tick 49. The
[certificates](../../../Rule30/HiddenFollowReturnTable.lean) follow
sets of possible prefixes. A high at the east end of a prefix
blocks one unknown neighbor. Otherwise the proof branches on
that neighbor. [Lean checks](../../../Rule30/HiddenFollowForced.lean)
all branches independently of the [generator](hidden_tile_follow_return.py).

## Reading the logic

For passage n let T = 80 + 68n and P = −10n. Take B = Bₙ. In the
same run, the row at T holds the carry at P − 1 and the sum at P.
The following [fixed table](../../../Rule30/HiddenFollowReturnLogic.lean)
fits into five sites over eight ticks. Each four-digit code gives
the result on AB = 00, 01, 10, 11 in that order.

| Code | Function | Tick | Site |
| --- | --- | --- | --- |
| 0000 | 0 | T + 6 | P − 3 |
| 0001 | A AND B | T | P − 1 |
| 0010 | A AND ¬B | T + 3 | P − 1 |
| 0011 | B | T + 3 | P |
| 0100 | ¬A AND B | T + 2 | P − 1 |
| 0101 | A | T + 4 | P |
| 0110 | A XOR B | T | P |
| 0111 | A OR B | T + 2 | P |
| 1000 | A NOR B | T + 1 | P − 1 |
| 1001 | A XNOR B | T | P + 1 |
| 1010 | ¬A | T + 1 | P − 2 |
| 1011 | A OR ¬B | T + 7 | P − 2 |
| 1100 | ¬B | T + 4 | P − 1 |
| 1101 | ¬A OR B | T + 1 | P + 1 |
| 1110 | A NAND B | T + 1 | P |
| 1111 | 1 | T | P − 2 |

Every entry is one raw cell. Choosing which function to inspect
is done by the observer. The table alone provides no routing from
these cells into a second phase change or a stationary detector.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_wave 0 0110101
python -m research.hidden_tile.follow.hidden_tile_follow_wave 1 0110101
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_return.py'
```

The tests check all 16 physical positions on 256 successive passages
for both control settings with the fast runner. They also verify
the stationary XNOR for all four inputs and regenerate the proof
tables byte for byte.
