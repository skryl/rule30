# Latch · one western cell selects the second mark test

A fixed site 2 oscillator follows `01111011111` from tick zero. Its
first missing high signals the generated mark. One tick later, the
four sites from −2 through 1 read `0011` for the first time. On both
negative inputs the oscillator stays in phase forever.

The table is `(ε, 1, (0101)^m, ε)` for any positive number of copies
`m`. Mark phase 3 on a true head. All four inputs `ab1` are covered.
Use `n = m − 1` as the Lean parameter. This extends the shortest
case of [Dual](../dual/README.md) to both live negatives and
arbitrary appendant length. The first generated mark still occurs
after exactly three commands on positives.

## The two dates

Both positives have the same true moving tap on both dates. On
`011` the first high arrives too soon to be the mark. On `111` the
second high is an echo of an already occupied mark. On `101` a
late high arrives even though the computation runs forever.

| Input | Early tap | Late tap | First raw mark | Response to a late edit |
|---|---|---|---|---|
| 111 | 1 | 1 | Early | Same missing high |
| 011 | 1 | 1 | Late | Clock restored forever |
| 101 | 0 | 1 | Never | Clock intact forever |
| 001 | 0 | 0 | Never | Clock intact forever |

The two dates are four ordinary ticks apart. With one copy they
are 27,695,250 and 27,695,254. Either positive produces the missing
high at tick 5,788,310,072. With two copies the dates are
113,441,675,410 and 113,441,675,414. All configurations of a fixed
table use the same geometry and reference phase.

The first command consumes a neutral bit. Its value changes the
elapsed time by four ticks. Command two conditionally writes the
leading one. Command three appends `m` copies of `0101`. The first
positive mark therefore reads a generated bit on a tape of length
`4m+1`. After `3+4k` commands the negative tape has length
`4(m+k(m−1))` and starts with zero at phase 3. For `m > 1` this
tape grows without bound.

## The physical memory

The receiver starts with one common western half-line at the early
date. Its last sixteen cells pack to `0x6a08`, lowest site first.
The nine-cell window beginning at the moving tap is live Queue data.
No other upper cells are required. The window values in the table's
row order are 359, 363, 150 and 470.

Four ticks later let `r` be the site of the later moving tap.
The eight cells immediately to its west have the following values,
packed from `r−8` through `r−1`.

| Register | Meaning | Effect of replacing the entire row from r eastward |
|---|---|---|
| 0x86 | Early mark recorded | Report for any replacement |
| 0x06 | Waiting for the late high | Report exactly when the new bit at r is high |
| 0x8a | Live negative | Keep the oscillator intact |
| 0x4a or 0xc6 | Early intervention | Keep the oscillator intact |

On the two positives every site strictly below `r−1` is identical.
Both have a high at `r`. The only deciding difference through the
tap is its immediate neighbor. If that neighbor is high, the local
OR in Rule 30 masks the late cell. If low, the late cell changes
the result. With either positive's common prefix through `r−2`,
the bits at `r−1` and `r` can be chosen independently. Their OR
determines whether there will ever be a missing high. The entire
strictly higher suffix is free.

For all five register values, the decision is also the AND of two
ordinary samples, the cell at `r−6` now and the cell at `r−1` one
tick later. After four ticks of further evolution the register and
exposed bit reduce to eight zeroes and that decision. Four more
ticks deliver it to the Flare gate.

## Interventions and scope

Changing only the actual marked cell at its own date removes all
marked parses there, restores the exact site 2 oscillator at every
tick and prevents every spatial report. Changing the late echo
after the early mark leaves the report time unchanged. Editing
the earlier high of `011` also prevents the report because the
change follows the moving ray into the real later mark. On each
negative input, performing either or both edits has no effect on
the oscillator. The ordinary unedited run requires no external
observation, intervention or timing signal.

The installer prepares one two-date test. The phase, tap geometry,
western plate and guard times come from the table, independently of
the two input bits. These bits enter via the actual raw Queue entry
rank. The input language is still small, and the answer equals the
second input bit. The result leaves open how to inspect an arbitrary
number of unknown candidate dates in a single autonomous execution.

## Verification

Import `Rule30.WatchHeadCanalLatchMemory` and open `Rule30.Cable.Latch`.
The module [Memory](../../../Rule30/WatchHeadCanalLatchMemory.lean) proves
`memory`, `polarized`, `indistinguishable`, `replaceBit` and `switched`.
The physical status bits agree exactly with the raw parser tests at
both possible dates. [Trial](../../../Rule30/WatchHeadCanalLatchTrial.lean)
proves the sixteen complete histories through `original`, `negative`
and `broken`. The proof covers every ordinary tick.
[Result](../../../Rule30/WatchHeadCanalLatchResult.lean) gives `initial`,
`equivalence` and `diagnostic` for the generated positive mark and
the moving simulation.

```sh
python -m research watch_head_canal_latch
python -m unittest discover -s tests -p 'test_watch_head_canal_latch.py'
```

The replay reduces the raw orbit by a verified 4,096-tick return.
It also runs a small stationary receiver with the live aperture at
tick zero, checking every intervening tick for all sixteen cases.
The shortened run gives the missing high at 2,822 and the spatial
report at 2,823 on positives. The much longer original prelude and
the permanent negative results are proved in Lean.
