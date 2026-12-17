# Dual · two generated dates on one oscillator

Use the cyclic table `(ε, 1, 0101, ε)` with a true head at phase 3 as
the mark. For every `n ≥ 0`, the inputs have the form `ab(1000)^n1`.
Both choices of `a` are admitted when `b = 1`. When `b = 0`, one
choice `a = Dual.negative n` is guaranteed. The calibration, the
entire west through site `141 + 72T`, the tap position, the data
interval and all detector sites are shared across the three histories.

After `4n+3` commands the input has been consumed. Phase 1 wrote the
leading one if `b` was high. Phase 2 has written `n+1` copies of
`0101` in either case. The positive first mark is the generated
leading one. The live negative sees `(0101)^(n+1)` at phase 3 and
returns to it after four commands with another genuine write. This
happens indefinitely.

## Two distinct dates

The raw clock has period two. A leading neutral bit changes the
starting rank by two, so the first mark is four ordinary ticks earlier
for `a = 1`. At the earlier date the later positive misses. At the
later date the earlier positive misses. The moving raw parser gives
the exact result on **both** dates for every input. A single high
cell is insufficient evidence of a raw mark outside its own date.

The encoder uses one particular raw clock whose reference row has
`0x34` beginning at site 9 above the Flare wall. A bounded search
on this reference alone chooses the phase for each length. On the
selected head tap, write `f(i)` for the sample at rank
`R − 16 + 2i` where `R` is the positive generated rank. The
antiperiodic reversal of this tap ensures some pair
`f(i+8), f(i+9)` is high while at least one of `f(i), f(i+1)`
is low. This is the guarantee for both positives and the live
negative companion. No command trace or supplied detector schedule
enters the phase search.

## Why the earlier change survives

A single inverse installation sets a 28-cell carrier plate immediately
below the moving tap at the later date. The plate is chosen from
two possible phases, using the shared reference at rank `R`. Its
nine-cell window beginning at the early tap must be high there and
again on that moving ray four ticks later. This condition admits 148
of 512 packed windows.

From a nine-cell window and the prescribed 28 lower cells four ticks
later, left permutivity reconstructs the whole 37-cell window at the
earlier date. Flip only the early tap in that window and evolve for
fourteen ordinary ticks. The original and edited rows then agree
everywhere below one moving site and differ on the site itself.
Phase 1 works for 89 windows, phase 2 for 129, and their union covers
all 148. The upper continuation is unrestricted. This local proof
accounts for all transient differences before the correction settles.
The changed cell continues west on a zero diagonal to the receiver.

Site 2 follows `01111011111` repeatedly. On each positive, the first
missing high occurs at `209T+314`, followed one tick later by the first
`0011` at sites −2 through 1. Here `T` is the later date plus 16.
The negative keeps exact least period eleven forever. On either
positive, changing the actual generated head to zero at its own
date invalidates the moving mark and restores the stationary clock
at every tick with permanent silence of the four-cell detector.

## Verification

Import `Rule30.WatchHeadCanalDualResult` and open `Rule30.Cable.Dual`.

- `initial` gives a single simulation relation on the fixed encoder.
  `advancing` proves genuine raw moves with exact positive durations.
- `qualified` proves the two-date test. `first` and `erased` prove
  the first raw report and its removal by an actual tap edit.
- `equivalence`, `positive` and `allTime` give the oscillator results.
  `diagnostic` and `Guard.veto` give the intervention and local correction.

Run `python -m research watch_head_canal_dual` for all 148 contact checks and
the shortest local replay. At `n = 0` the inputs `111` and `011`
first mark at ticks 27,695,250 and 27,695,254. Input `101` stays
live. The common first missing high on the positives is at tick
5,788,311,744. The script checks the raw windows and the overlap.
The all-time stationary claims use the Lean proofs.

The guarantee covers two possible dates separated by four ticks on
this specific family. Both positives use a common later sampling
aperture. The unpromised fourth input can produce a false positive.
An indefinite stream of unscheduled generated marks remains open.
