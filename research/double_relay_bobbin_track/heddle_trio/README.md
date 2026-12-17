# Three cyclic tag commands on a stationary register

On the same infinite Rule 30 orbit, read **every queue, including
every generated symbol**, for the cyclic table `[01, 1, 01]` on either
`01` or `11`. Scan just sites −5 through 3. There is no clock input,
time cutoff or selected command number. Starting from `01`, any return
to the first phase allows a single edit of the current head which
switches the entire subsequent execution to the other cycle.

This is a bounded example. Both source tapes run forever and neither
ever exceeds length three. There is one independent bit. The alarm
records which cycle is running. It does not report a halt.

## Row and decoder

Use the [Heddle](../heddle/README.md) western control.
Sites 0 through 35 are the bits of `0xbef0997a + 4b`, low bit first.
Only site 2 varies with b. Sites from 36 onward may be arbitrary, including
blank. At every ordinary tick read the following table. Omit all other
ticks. Strings are in increasing site order. A list of sites specifies
the physical cells to read **in that order** to get the queue.

| Sites −5 to −1 | Command | Ordered queue sites | Head site |
| --- | --- | --- | --- |
| `01100` | 0 | 2, 3 | 2 |
| `11010` | 1 | 0 when site 1 is high, otherwise 0, 1, 2 | 0 |
| `11100` | 2 | 3 when site 3 is high, otherwise 3, 2, 0 | 3 |

[Trio.every](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioReplay.lean) proves
both directions of this decoder for all time. The matched ticks happen
to be 11n, 11n+3 and 11n+6. No rule looks at n. Site 2 alone has the
marker `1011` at each cycle start when b is high, and never when low.

| Command | Low queue | Low write | High queue | High write |
| --- | --- | --- | --- | --- |
| 0 | 01 | empty | 11 | 01 |
| 1 | 1 | 1 | 101 | 1 |
| 2 | 1 | 01 | 011 | empty |
| Return | 01 | | 11 | |

The pop and conditional write are [CTS.next](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioProgram.lean)
at every transition. The [socket proof](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioSocket.lean)
checks all occupied cells. The three writes in row group n are exactly
the three future raw heads of commands 3n+2, 3n+3, 3n+4 in FIFO order.
For example the middle command writes 1. On low it is consumed by the
third command in this cycle. On high it waits until the middle command
of the next cycle. Both stored bits at every return are generated.

## Single-head diagnostics

* Change only site 2 at any low return, including any positive cycle n.
  The rest of the decoded queue stays `1`. [Capture](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioRepeat.lean)
  gives the legal CTS orbit from `11` for every subsequent command.
  The marker starts at that return and repeats every 11 ticks, with
  no earlier false positives. No western repair is made.
* Change only the middle head at site 0. The next physical head three
  ticks later at site 3 is reversed on either cycle. This uses the
  right edge of the light cone.
* Clear the high at site 3 on the third command of any low cycle.
  After five more ticks the controller enters permanent high storage.
  The complete `11` execution can then be read from that return on.

The last two [tests of the circuit](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioControl.lean)
check physical influence. The source with its singleton high erased
would halt. Only the first intervention claims faithful handling of
the edited source from the edit itself.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleTrioRepeat
python3 -m research double_relay_bobbin_track_heddle_trio 0 --rounds 12 --switch 5
python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_heddle_trio
```

The replay independently tracks the author of each bit and prints
−1 for the original pair.
