# One stationary oscillator for all binary parity data

Read **00 at sites −32 and −31 every tick**. The first occurrence
coincides with the first missed high on the 13-tick oscillator at
−31, or equivalently the second of two consecutive lows there.

Every bit of the input word matters. Change any one data bit, update
its companion in the encoding, and the run switches between a break
and perpetual oscillation. There is a separate physical intervention
test. On a copy at the instant the generated result reaches the
Queue head, flip **one cell**, the occupied tap. For odd parity this
erases every marked parse there and keeps the oscillators at −31
and −7 in phase forever. For even parity the flip triggers an alarm.
The ordinary run uses no edits.

At any fixed data length and expansion depth **all binary words**
use the same reference clock, period, tap ray, data width, receiver
sites and marked program. Contact times are different for every
word. The positive alarm dates are also all different. A receiver
does not need a date, a strobe or an address input.

## A balanced source

Use the [four-phase parity program](../../watch_head_canal/parity/README.md)
with rules empty, 0, 00 and 1. The mark is a one at phase zero.
For data bits b in order, concatenate the following pieces.

1. One block `01b00110` per bit, followed by `0101`.
2. One block `01c00100` per bit in the same order with c = 1 − b,
   followed by `01000100`.

For length L and H ones the first generation writes

```
0^(4L+2H+1)   1   0^(4L−2H+2).
```

Every data bit redistributes two zeros across the single one.
That one is read at phase 1 or 3 according to the parity of H.
It writes a 0 or a 1. After the trailing zeros the new singleton
reaches the head at phase zero, exactly at command 24L + 16.
All earlier phase-zero reads are zero. A negative consumes its
singleton and remains empty.

As in [Layers](../../watch_head_canal/layers/README.md), the replacement
0 → 0100 and 1 → 0001 can be repeated d times before starting.
Each extra generation reconstructs the preceding tape. Put
M = 16L + 12, N = 4^d M and A = (N − M)/3. The exact counts are

| Quantity | Count |
| --- | --- |
| Raw tape length | N |
| Completed generations | d + 2 |
| Commands before the generated singleton K | 4A + 24L + 16 |
| Nonempty appends before K | A + 6L + 5 |

The installed table extends only the marked appendant to `1000000`.
This keeps the full history through the first mark, preserves every
negative command and makes the marked command long enough to include
the break. The four-phase program and the extended table give the
same answer.

## One ray and a variable contact

The installer takes only the raw tape. The [Layers scan](../../watch_head_canal/layers/README.md)
recovers its coarse cells from the length and sums over the original
appendant entries. It returns K and the duration u in Queue strobes.
It does not need the parity or a supplied expansion depth. The scan
still computes timing information dependent on the data.

Write E for the actual initial Queue rank, j = 3K and b for the
answer written by the source. The identity proved for the scan is

```
E + u = (5 + 2b) × 2^j.
```

The strobe multiplier 6929 from [Frame](../frame/README.md)
preserves all tap locations and the loaded table. The period is
P = 6929 × 2^11. The two possible final ranks differ by 2^(j+1),
so one phase choice for K gives the correct reading at tap j + 1
on both. Above and including this ray, the input enters the common
master clock only by its literal rank E. Even strictly above the ray,
all input tapes remain distinguishable at any common time.

Let T = P × 8 × 2^j and U = Pu. Set s = (T − U)/533 and translate
the entire source installation east by 533 × 40s sites. The plate
ends just before the selected tap. The ray now starts at 40T + 320
on every word, and passes through the tap at 40T + 320 + U at
contact. The receiver stays fixed at its original sites.

On odd parity the four-site oscillator breaks at F = 130U + 961 +
1677 × 40s. The two-site 00 and the missed high at −31 occur at
F + 98, still during the actual marked command. In particular
F + 2210s = 130T + 961. Western receivers 533m sites away respond
1677m ticks later, also within the marked command when 4m ≤ U.

## Boundaries and checks

The source accepts arbitrary binary data through this structured
encoding. It computes parity, a regular language. The installation
uses a prepared final inspection with the time derived from a
bounded generation scan. A self-timed test at every possible
generation of an arbitrary tag run remains open.

Import `Rule30.CompassBellApertureSevenSoundParityFamily` and open
`Rule30.Watched.Control.Seven.Edge.Sound.Balance`.

* `generation`, `history`, `path`, `timed` and `valid` prove the
  source accounting and the scan identity.
* `family`, `distinct`, `readback` and `toggle` cover the common clock,
  injective dates, recoverable data and sensitivity to every bit.
* `Final.moves`, `Final.generated`, `Final.command`, `sim` and
  `correct` connect the loaded moving source to the fixed detector.
* `positiveRun`, `negativeRun`, `single`, `Final.free` and
  `Final.induced` give the single-cell intervention tests.

```sh
python -m research compass_bell_aperture_seven_sound_balance 1 4
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_balance.py'
```

The first command checks all sixteen words at depth one. There are
416 commands before the generated contact, sixteen different contact
times and eight alarm dates. The executable checks the scanner against
an independent cyclic-tag run. Lean verifies the full Rule 30 claims.
