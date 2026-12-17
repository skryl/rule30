# One register at a permanent Rule 30 column

The [two-sample stationary reader](../retry_sparse/README.md)
works with **one persistent natural number** initially set to zero.
The decoder receives two fresh bits from one fixed site per command.
Its program and site are fixed. It receives no input width or command
number and stores no separate phase, tail length, append register or
sampling calendar. The current number determines the next two
observation dates.

[Single.stationary](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleStation.lean)
proves the same arbitrary-late halt reports for the fixed eight-rule
two-counter interpreter. A one-cell perturbation upstream of either
stationary measurement still changes the corresponding decision on the
same unmodified prior register, subject to the original intervention
conditions.

This is an external arithmetic observer. The register grows without
bound and can hold the entire pending tape. Reference bits still need
the program's Rule 30 clock calibration. A storage bound on the state
between measurements gives no running-time bound for those calculations
or finite-state implementation.

## What the integer means

At command n let T be the register value, w the initial word, and u the
current raw tape. Write I for the first n letters of w, or all of w if
it is shorter. Write V for u after removing the remaining letters of
the original input. With the usual low-first octal body B, the exact
identity is

```text
T + B(I) + 1 = 8^n (1 + B(V)).
```

The [low n octal digits](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleLate.lean)
of T are 1 for each initial high and 3 for each initial low, then 7
for every command beyond the original input. All higher digits are
4 or 6, followed by zeros. Therefore n is exactly the length of the
trailing run of odd octal digits, counting from the least significant.
A 7 in that run means the initial boundary has already passed. The
upper integer H = floor(T/8^n) is B(V). Its bit length gives the
exact shift for an append.

During [the first pass](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleEarly.lean)
the lower digits account for head skips. Appends are provisionally
placed directly above the consumed prefix. This avoids guessing the
initial width. When the initial input ends, T already equals the
actual elapsed time divided by the panel period. The same quantity
remains correct at all later commands.

## One step

Let S = 8^n and L = T mod S. At the fixed site g, read the next
two bits at

```text
g + Diagonal.date p (3n+1)
g + Diagonal.date p (3n+2).
```

Compare the pair with the reference at phase `9 S − z mod (8 S)`,
where the subtraction applies after the modulus. The first mismatch
gives high. Only a second mismatch gives low. Two agreements give
empty. Before the boundary, try z = L. If this gives empty, retry
the same raw pair with z = T. After the boundary go directly to
z = T. On the ordinary trajectory the low trial would always give
empty after the input, as proved in [Single.blank](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleRun.lean).

Let d be 1, 3 or 7 for high, low or empty. A high selects the current
rule's body shifted left by the bit length of H, giving W. Otherwise
W is zero. The [arithmetic update](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleStep.lean)
is

```text
T′ = L + d S + 8 S (H + W)     for a successful initial trial
T′ = T + d S + S W             for a full comparison.
```

If M is the maximum appendant length, [Single.size](../../../Rule30/DoubleRelayBobbinTrackRetrySparseSingleBound.lean)
gives `8^n ≤ 7T+1` and `T < 8^(n + nM)`. This bounds the persistent
state by 3n(1+M) bits regardless of the unknown initial tape length
and the potentially enormous panel period.

## Physical check

The single rule writes `0` on a high. Start with `1` and read column 0.
The second command consumes the newly generated low.

| Register before reading, octal | Ticks | Raw pair | Result |
| --- | --- | --- | --- |
| 0 | 16, 24 | 11 | High |
| 41 | 27, 29 | 00 | Low |
| 71 | 36, 37 | 00 | Empty |
| 771 | 41, 43 | 01 | Empty |

The tests resume each step in a fresh reader from the one integer.
They also check two edits against full Rule 30 light cones. Flipping
tick 15936, site 15899 changes empty to low at column 16000.
A different program writing `1` changes high to empty at column
32768 after an edit at tick 32320, site 32290. Both keep the
earlier measurements and pre-edit register unchanged.

```sh
lake build Rule30.DoubleRelayBobbinTrackRetrySparseSingleStation
python3 -m research double_relay_bobbin_track_retry_sparse_single
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_retry_sparse*.py'
```
