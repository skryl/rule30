# One station for many Siren delays

A single Rule 30 layout handles an arbitrarily large finite set of paired
runs. The positive runs trigger Siren at different times. Each has already
consumed and copied at least five full generated flags before the shared
contact. Their quiet companions run forever without a report.

The result concerns **one restricted cyclic tag program**. A size parameter
chooses the layout and a single late opportunity. No test of these inputs
establishes an unbounded sequence of opportunities on one installed row.
General cyclic tag halting and universality remain open.

## Source family

Use phases 0, 1, 2 with appendants `ε, 110, ε`. Mark a high read at phase
0. Compile once with Siren. Ordinary bits become `b000` and the reserved flag
is `F = 0110`. Its two interior highs each append another F.

Choose nonnegative integers `s, n`. All slots `0 ≤ j ≤ s` use one common
installation. Superscripts below denote repetition.

```text
r    = 3j + 1
stem = 0^(3j) (010)^r 0^(18(s−j)+2)
m    = 18s + 5 − 6j
M    = 27s + 13 + 3n
K    = 4M
L    = 9s + 6 + 3n

positive    stem
quiet       stem 1 0^(M−m−1)
```

The productive phase-1 reads generate `(110)^r` on both branches. On
the positive run the generated word starts at phase 2. The second generated
bit gives the **first** marked source step `m+1`, numbered from zero.
The first complete train at the queue front is `F^r` after `4(m+3r)`
compiled pops. At command K it has grown to `F^L`. There have been
`L−r = 9s+5+3n−3j` earlier complete flag heads. The quiet suffix high
lands at phase 2, writes nothing and shifts the generated word to phase 1.
Now every 110 regenerates itself and the mark never occurs.

For example `s=3, n=0` gives eight runs on one layout.

| Slot | First marked source step | Earlier flag heads | Common command K |
| --- | ---: | ---: | ---: |
| 0 | 60 | 32 | 376 |
| 1 | 54 | 29 | 376 |
| 2 | 48 | 26 | 376 |
| 3 | 42 | 23 | 376 |

## How the dates agree

Let `E_j` be the Binary age of the encoded positive stem, `A` the age
of `F^L` at K, and `δ_j = E_j−E_s`. The quiet companion adds exactly
`H = 2^(K+1)` to its initial age. For every earlier slot, the 2-adic
order of `δ_j` is `12j+5`. Also `0 ≤ δ_j < 2^K`.

The raw header has 40 cells. Its unit period is `P = 2^25`. On the
rank-`K+1` tap a shift by H units changes polarity and a shift by 2H
preserves it. Choose a common initial phase, then a strobe multiplier
`p ≡ 1 (mod 4)`. Starting with slot s, work backwards. To reverse the
sample at j, add `H / 2^(12j+5)` to p. This changes its phase by an odd
multiple of H and preserves every slot already set. These choices use
clock samples and initial ages. They do not run the marked source.

Each input is loaded at the chosen common phase plus p times its own age.
The physical strobe is `Pp`. All slots meet the same panel at ordinary
tick `T = Pp(A−E_s)`. Positive slot j reaches K at `T−Pp δ_j`. Its first
pop lasts `3Pp 2^K` ticks, so T falls in its first third, exactly at
launch for slot s. Each quiet companion passed K strictly earlier. Its
tap at T is a calibrated high. No command qualification on that branch
at T is assumed.

## Physical and diagnostic claims

The real seed has the fixed Canal western background, zero eastern
background, patch start −327 and one common patch length. Its actual
moving rows carry the Binary table, the parsed tape and the unique next
duration at **every** command. The raw K tap at each launch equals the
head bit. At all later offsets the same ray carries it up to a shared
polarity. This polarity is correct at the chosen date in all slots.

* At T the paired rows differ at exactly one site, `31+41(T+1)`.
* The stationary two-cell detector at 0 and 1 is checked at every tick.
  Every positive first reports at `130T+201`. Every quiet run is silent
  forever. The full Canal pulse passes site 0 only on that same positive
  date. No full pulse occurs anywhere before `T+72`.
* A **diagnostic** flip of the leading bit at launch complements its ray
  at contact. A separate single-cell flip at T replaces the entire future
  by the companion's future. It cancels or creates the report while
  preserving all earlier history, including both writes of every missed
  packet. Neither diagnostic change is part of the autonomous runs.

The paired rows can differ in many cells at preparation. This construction
does not show identical earlier receiver histories, an outcome-independent
infinite supply of contacts, or a physical alarm for an arbitrary program.

## Verification

The namespace is `Rule30.Copper.GuardBatch`. The module names below use
the prefix `Rule30.CopperGuardBatch`.

| Modules | Main results |
| --- | --- |
| base, Step, Train, Live | `timing`, `train`, `quietLoop`, `trigger`, `livePair` |
| Age, Tune | `gapPair`, `oddGap`, `tuned` |
| Socket, Move, Contact | `loaded`, `advance`, `during`, `direct`, `latch` |
| Encoding, Alarm | `geometry`, `moved`, `exactAlarm`, `broken` |
| Switch, Carrier, Miss | `switch`, `veto`, `movie`, `retention`, `missed`, `sole` |

```sh
lake build Rule30.CopperGuardBatchMiss
python3 -m unittest discover -s tests -p 'test_copper_guard_batch.py'
c++ -O3 -march=native native/copper_guard_bank.cpp -o /tmp/guard-bank
python3 -m research copper_guard_batch --native /tmp/guard-bank
```

The Python tests replay finite source traces and check all 256
anti-periodic colorings with half-period eight. The optional C++ check
runs 512 full unit strobes on the real 40-cell header and tests calibration
on a smaller rank with synthetic offsets. It found the rank-8 tap at −35,
phase zero and multiplier 281. The full installation, timing and infinite
quiet claims are Lean proofs.
