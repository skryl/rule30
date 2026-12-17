# A moving command sets the delay of a stationary tag queue

On one ordinary Rule 30 orbit a [moving command](../heddle_feed/README.md)
enters site 34 at tick T. From T+77, the [Trio reader](../heddle_trio/README.md)
recovers **every subsequent queue** of a second tag computation.
The moving source keeps running in the same orbit. There is no transfer
between simulations.

For the incoming bit b, the stationary program `(01, 1, 01)` starts on
`b1`. A singleton `1` is emitted at the middle command of every cycle.

| b | Three successive queues | Remaining tail before appending 1 | Delay to that 1 at the head | Head site |
|---|---|---|---:|---:|
| 0 | 01, 1, 1 | empty | 3 ticks | 3 |
| 1 | 11, 101, 011 | 01 | 11 ticks | 0 |

The second and third columns determine the delay by FIFO order.
Changing only site 34 at T changes every subsequent queue. It
reverses exactly the first and third heads of each triple and changes
the delay of every middle singleton. Each command of the second program
occurs at one of the reader's fixed cells.

## Example with an earlier intervention

For the two Bridge inputs `10` and `01`, the generated command is
the second bit. At tick 2776 it occupies site 4421. It reaches the
stationary input at tick 7163. Either flipping it upstream or changing
only the input at tick 7163 starts the other stationary computation at
7240. The two effects agree on every later queue, even though the
surrounding rows need not match.

```sh
python -m research double_relay_bobbin_track_heddle_trio_intake 01
python -m research double_relay_bobbin_track_heddle_trio_intake 01 --edit upstream
python -m research double_relay_bobbin_track_heddle_trio_intake 01 --edit input
```

[The general proof](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioIntake.lean)
covers any selected command of a live source and gives the earlier
writer for generated commands. [The intervention proof](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioIntakeEdit.lean)
includes both sites and the delay calculation. [Tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_heddle_trio_intake.py)
track the parent command of each head independently.

The upstream rank is chosen when preparing the row. The receiving
program has bounded queues and never halts. This leaves open reception
of successive independently chosen delays indefinitely.
