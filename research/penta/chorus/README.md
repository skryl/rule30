# Chorus gives each slot a common public alarm time

For a particular Penta slot, every source program and input has the same
11-tick heartbeat at Rule 30 site 2 up to a public deadline. On that tick
a reported halt removes the expected high and produces the first vertical
`00`. Otherwise the heartbeat repeats forever. The public deadline depends
only on the slot and a freely chosen retry number.

**Each slot requires its own prepared row.** The external reader still
selects the private contact inside that row. A public deadline solves the
problem of when to look at each installation. It leaves open how to let
one installation run until the unknown halt time.

## From a raw bit to a deadline

[Flare Pin](../../flare/pin/README.md) accepts a bit from a moving ray at site `A`
and time `T`. Its western strip is computed from two boundary histories
strictly before `T`. A high bit reaches site 2 as the first missing high
at `T + 2 A − 3`. A low bit keeps the heartbeat intact forever.

For the queue head and the separate empty probe, thirteen consecutive
retries include a sample with `T ≡ 1 mod 26`. Each retry repeats the
same raw bit. For any common upper bound `H ≥ T`, place the receiver at

```text
A = 15 + 143 (H + 1) − floor(T/2)
D = 28 + 286 (H + 1).
```

This gives the correct local phase, ensures `A ≥ 32 T + 22` and makes
`T + 2 A − 3 = D`. The western preparation preserves earlier visits on
the required moving rays. Flipping only the physical contact bit at time
`T` reverses the alarm outcome.

[ChorusBound](../../../Rule30/PentaChorusBound.lean) and
[ChorusInstall](../../../Rule30/PentaChorusInstall.lean) give an explicit finite
bound `H` for every bounded input length, command index and retry count.
At raw command `n`, only the first `n+1` initial bits could have reached
the head. [ChorusPrefix](../../../Rule30/PentaChorusPrefix.lean) proves that
truncating longer inputs there preserves both tested bits. Thus the
public bound also works across unbounded input sizes.
[ChorusTwin](../../../Rule30/PentaChorusTwin.lean) proves that this truncation can
only occur during zero-valued warmup. Every positive universal report
uses the entire input and a command after the original tape was consumed.

## What Lean proves for the fixed source

[ChorusUniversal](../../../Rule30/PentaChorusUniversal.lean) uses the fixed
five-appendant [Pulse source](../../../Rule30/PentaPulse.lean). Its queue stays
live, including after the simulated two-counter machine halts. The halt
message is a generated high at a scheduled command.

* `uniform` proves equality of complete site-2 traces before the public
  deadline, across all source instances for the chosen slot and retry.
* `readAt` proves that some installation reads low at its deadline exactly
  when the source terminates. `fixed` gives the equivalent vertical detector.
* `permanent` proves that on termination every sufficiently late installation
  reports. `cofinal` allows arbitrarily many missed slots provided arbitrarily
  late ones still get tested. `silent` proves permanent clock integrity in
  every installation of a nonterminating source.
* [ChorusDates](../../../Rule30/PentaChorusDates.lean) proves that deadlines increase
  strictly with the slot when the retry numbers are nondecreasing.

The quantifiers matter. For a source instance `s` this gives
`∃ j, detects (row s j)`. The target remains a single row `row s`
with one local detector that can wait indefinitely.

## Why the private contact still matters

Let `P` be the board period, `n` the raw command index, `v` the current
binary queue and `k` the selected retry. The head appointment obeys

```text
T = 1 + P · 8^n · (body(v) + 4 + 8 k)
body([]) = 0
body(b :: w) = 4 + 2 b + 8 body(w).
```

Consequently `floor((T−1)/(P · 8^n)) mod 8` is 2 for a high head,
0 for a low head and 4 for an empty queue. This holds even if the
retry number is hidden. The proofs `privateDate`, `disclosure` and
`empty` in ChorusDates expose the remaining work. Computing the
appointment already discloses the answer to someone who knows the
board scale and command index.

## Replays

```sh
make orbit_fast
python -m research penta_chorus
python -m research penta_chorus --tapes
python -m unittest discover -s tests -p test_penta_chorus.py
```

The default run checks ten independent rows with two different eastern
continuations at each of five contact times. Contacts at ticks 1, 27, 53,
79 and 105 all give deadline 30,344. The tests compare every heartbeat
bit through an earlier deadline and repeat with the contact flipped.

The larger AVX-512 replay uses short-header initial tapes at command zero
and scans site 2 through tick 952,408. All three appointments have
`T = 3,329` and `A = 474,541`. Their board scales can differ.

| Initial tape | Probe | Contact bit | First vertical 00 | After contact flip |
|---|---|---:|---:|---:|
| Empty | Head | 0 | None | 952,408 |
| 1 | Head | 1 | 952,408 | None |
| Empty | Empty | 1 | 952,408 | None |

The replays exercise the physical adapter at small scale. The general
quantified results above are Lean proofs.
