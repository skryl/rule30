# A recurring AND pulse and XOR update on the Five clock

[Seesaw.autonomous](../../../Rule30/QueueDialSeesawResult.lean) computes an AND
on the two standard late [Drum](../../penta/drum/README.md) contacts. A five-block
loop restores both operands. A four-block loop replaces the first bit
by their XOR and keeps the other. Both loops run indefinitely from
a finite patch with a common periodic west for each loop and a blank
east. There are no assignments on the ordinary orbits.

The two-bit register uses four Five phases. The first operand is a
genuine early pin. The second is available in complemented form three
cells to its east. Both values come from the register. There is no
external source of fresh tokens in either loop, and this does not
implement the [Triad](../../penta/triad/README.md) instruction table or long wires.

## Coordinates

Let the initial pair be a,b. In hold mode take k = 5j and q = a.
In XOR mode take k = 4j and q = a XOR (b AND the parity of j).
At every j ≥ 0 put T = 39k and X = −18k.

| Tick | Site | Bit |
|---:|---:|---|
| T | X−1 | q |
| T | X+2 | NOT b |
| T+7 | X | NOT (q AND b) |
| T+8 | X−1 | q AND b |

The [diagnostic theorem](../../../Rule30/QueueDialSeesawResult.lean) allows
either early cell or both to be flipped at T. The two late contacts
then give the exact result for the changed inputs. No other cell is
changed by the tester. A valid Five packet still returns, although
the physical edits can leave additional information about the original
pair in that packet. The logical hold and XOR formulas apply to the
ordinary executions.

## Register path

Starting with [Quint](../quint/README.md) encoding, the first block
uses three instructions. All have a duration of 13 ticks.

| Width | Value | Purpose |
|---:|---:|---|
| 20 | 356242 | Expose the input pair |
| 18 | 94211 | Generate the AND and its complement |
| 19 | 140453 | Return to a Five packet |

[Opening](../../../Rule30/QueueDialSeesawOpen.lean) gives the early contacts
after the first 13 ticks. To use the clock above, start the board
there and translate the origin six sites west. The total shift across
the three instructions is the usual 18 sites west in 39 ticks.

[Return](../../../Rule30/QueueDialSeesawReturn.lean) checks the physical
transitions with arbitrary unused eastern data. The ordinary
comparison block preserves both bits in distinct phases.

| q,b | Entry phase | Exit phase | Hold after 0101 | XOR after 001 |
|---|---:|---:|---:|---:|
| 00 | 2 | 3 | 2 | 2 |
| 01 | 4 | 4 | 4 | 0 |
| 10 | 1 | 0 | 1 | 1 |
| 11 | 0 | 1 | 0 | 4 |

[Control](../../../Rule30/QueueDialSeesawControl.lean) permits an arbitrary
following tape after the comparison, hold or XOR. For indefinite
operation [Field](../../../Rule30/QueueDialSeesawField.lean) constructs a common
fixed half-row under each translated return. The
[clock proof](../../../Rule30/QueueDialSeesawClock.lean) gives periodic exteriors.

## Checks

```sh
lake build Rule30.QueueDialSeesawResult
make orbit_fast preload_fast
python3 -m research queue_dial_seesaw 30
python3 -m unittest discover -s tests -p test_queue_dial_seesaw.py
```

The [replay](queue_dial_seesaw.py) starts 13 ticks before the first
pin and checks both inputs, both output polarities, all post-comparison
packets and the final phase. It also tests the four possible edit
masks on the last comparison.
