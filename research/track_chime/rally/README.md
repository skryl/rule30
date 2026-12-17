# Any one of arbitrarily many contacts can ring the same station

Site zero listens on **every tick**. Put any number of independent
contacts in the initial row, with no change to the receiver. The
first armed contact launches a westbound marker four ticks later.
All contacts inactive means an exactly 137-periodic trace forever.

There is also a logical interpretation on the same rows. For the
fixed eight-rule [Latch](../../double_relay_bobbin_track/latch/README.md) with
payload `010`, the stationary report agrees with entry into the
terminal cycle for two classes of messages.

* Every contact is inactive.
* Exactly one contact is a primary call. Any number of other contacts
  can be retries in arbitrary positions, before or after the primary.

The physical OR of all contacts holds even outside this protocol. The
terminal equivalence uses the protocol. All contacts are initialized
before evolution. The construction still needs a sender driven by a
late event in the general computation.

## Independent sites

The literal [Uniform](../../track/uniform/README.md) header `10000001` begins at
site 15. From site 23 each block occupies 548 cells, exactly four
periods of the [Steer plate](../../quick_library/steer/README.md). For contact
index i starting at zero, let Q = 101 + 548i.

| Contact | Site Q | Site Q + 360 | Change in first sweep pair's output length |
| --- | --- | --- | ---: |
| `.` inactive | 0 | 1 | 0 |
| `C` call | 1 | 1 | +3 |
| `R` retry | 1 | 0 | 0 |

Every other cell in the block follows the original plate. In particular
any one of the call sites can be raised by **one initial cell change**.
All arrays of the same length use the same trailing guard, padding and
program. The [padding proof](../../../Rule30/TrackChimeRallyProtocol.lean)
makes no use of the commands when choosing that suffix.

The [first active block](../../../Rule30/TrackChimeRallyPlace.lean) still
has intact plate to its west. The bit at Q changes a 16-cell window
to `0xcde7`, low bit first. Four ticks later there is a westbound
marker at Q − 1. That marker advances 19 cells every 65 ticks,
independently of all later blocks. With no active blocks the guard
instead keeps moving east forever.

The [station](../../../Rule30/TrackChimeRallyAlarm.lean) tests for 1 at t, 0
at t + 1 and 0 at t + 11, all at site zero. No clock or array length
is an input to that test. In a positive run the first completion lies
between Q and 52 + 65 ⌊(Q − 4)/19⌋. Thus the wait can be arbitrarily long.

## Why the eight-rule machine agrees

One [pair of sweeps](../../../Rule30/TrackChimeRallyCode.lean) on a word of
length 4t + 1 selects positions 2, 6, 10 and so on. Write one leading
zero and substitute `0 → 0` and `1 → 0100` on the selected stream.
Each block contributes 137 selected digits. An inactive block or retry
emits 350 bits. A primary emits 353.

For n contacts choose a power of four S ≥ 8(137n + 145).
The [common suffix](../../../Rule30/TrackChimeRallyFit.lean) is built from the
inactive prefix alone. It aligns that first substitution and the next
selection, then uses a run of ones and zero padding to enforce the
following sizes and bit position.

* With one call the result has length 8S. This power of two forces
  repeated halving to a singleton.
* With all blocks inactive the result has length 8S − 3. The next
  pair of sweeps gives length 5S and a one at position 2S. Further
  [selection](../../../Rule30/TrackChimeRallyLive.lean) reaches the live cycle
  `00100 → 010 → 00100`. No earlier sweep reaches a singleton.

An external reader on the [same physical row](../../../Rule30/TrackChimeRallyRow.lean)
detects three highs ten commands apart exactly when the station reports
on this protocol. Lean also proves the stationary deadline precedes
every scheduled moving read. This predicts a restricted computation.
An unknown-time halt packet from a universal table remains open.

## Replay

```sh
lake build Rule30.TrackChimeRallyProtocol
make orbit_fast
python -m research track_chime_rally
python -m unittest discover -s tests -p test_track_chime_rally.py
```

Four contacts use 324,557 literal input digits in the replay. The first
completions for `C...`, `.C..`, `..C.` and `...C` are 344, 2,190, 4,070
and 5,947 respectively. These dates come from raw replay. The proof
covers all lengths, arbitrary legal retry placements and infinite silence.
