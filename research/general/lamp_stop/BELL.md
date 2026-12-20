# A stationary three-cell borrow alarm

Every 28 ticks the same physical sites accept two fresh bits. A
three-cell detector watches **every tick**. No date, threshold or
first match index is an input to the detector or the installer.

| Tick | Observed sites | Contents |
|---|---|---|
| 28n | −3, −2, −1, 0 | b 0 0 a |
| 28n + 1 | −3, −2, −1 | (NOT b) b a |
| 28n + 2 | −2 | NOT (a AND NOT b) |
| 28n + 2 | −3, −2, −1 | 001 exactly when a AND NOT b |

The bit a enables subtraction of one from the single-bit operand b.
The result being monitored is the **borrow**. The only matching
input pair ab is 10. All other ticks are silent, including the
transient after a positive match. Later matches still work.

## Why the same hardware can report again

The [installer](../../../Rule30/LampStopBorrowBell.lean) puts 24
alternating cells immediately west of b. In nine ticks the eastern
end of that interval grows by at least two cells against any data
to the east. This forces the two cells on a moving boundary for
28 ticks. The inverse below that boundary depends only on the
desired next input row. Both bits of the present input remain
independent of this entire continuation.

On a 10 input the detector sees 001, then 111, 000 and 100 before
the local checkerboard recovers. The [pulse proof](../../../Rule30/LampStopBorrowBellPulse.lean)
checks this transient and the handoff. In particular the detector
cannot fire early as the next operands arrive.

For a [finite list](../../../Rule30/LampStopBorrowBellList.lean)
of n entries the patch occupies at most 112n sites, from 1−112n
through 0. Outside it the west is the fixed checkerboard with even
sites high and the east can be zero. The proof permits arbitrary
eastern data, proves silence forever after the last entry, and
allows replacing a single operand cell at any record boundary.
That diagnostic change can affect only the current report.

The [infinite version](../../../Rule30/LampStopBorrowBellStream.lean)
defines one initial row by finite truncation at each site. It has
the same exact detection rule without a final record. An arbitrary
infinite stream can require nonperiodic western data. Both versions
supply the operand stream at initialization. A machine that
generates later operand pairs as a function of previous results
would require an additional connection.

[A fixed periodic carrier](BELL_CARRIER.md) now covers an arbitrary
finite prefix followed by a quiet or active command repeated forever.
Both use phases of the same period-363,832 western stock.

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_bell 11 00 01 10 11 10 10
python3 -m research.general.lamp_stop.borrow_bell 11 00 01 10 11 10 10 --flip 1 0
python3 -m research.general.lamp_stop.borrow_bell 11 00 01 10 11 10 10 --flip 3 -3
python3 -m unittest tests.python.general.test_lamp_stop_borrow_bell
lake build Rule30.LampStopBorrowBellStream
```

The [raw replay](borrow_bell.py) sees hits at ticks 86, 142 and
170. Flipping site 0 of record 1 adds a hit at tick 30. Flipping
site −3 of record 3 instead removes the hit at tick 86. Records
are numbered from zero. The tests also include 128 independently
selected quiet pairs before one live pair at tick 3,586.
