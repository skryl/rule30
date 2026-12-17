# A finite-state obstruction on actual Queue inputs

A continuously active detector reading just site zero of the [Post preparation](../post/README.md) cannot in general recognize tag halting. [Literal.one_rule](../../../Rule30/PentaPostRule.lean) proves this for the single cyclic appendant `1`. A low removes a symbol and a high puts another high at the back. Only all-zero words halt. Even if the detector is chosen separately for each length `n`, at least `n` internal states are necessary for this decision on all words of length `n`.

This obstruction uses real literal inputs on blank tails. It depends on access to **all binary input words**, including arbitrary prefixes. It leaves open detectors for specially compiled subsets, additional observation sites, delayed arming from an external clock and different preparations.

## What enters the station

Fix any cyclic tag program as header and any input length `n`. The literal `10 ++ w ++ header ++ 1` is shifted so the last high starts at site `-n`. Let `A = n + |header| + 1`. All station traces are identical before time `A`. Their next `n` readings, at times `A` through `A+n-1`, run through **all binary strings of length n** as `w` varies.

The reason is triangular. At time `d` a fresh bit from site `-d` enters with XOR coefficient one. The contribution of sites to its east is already fixed. [Literal.free](../../../Rule30/PentaPostSlice.lean) constructs a word realizing any requested block. [Literal.suffix](../../../Rule30/PentaPostCylinder.lean) proves that the first `m` of these readings depend only on the last `m` input symbols.

## Why a late alarm forces early alarms

A [Bell](../../../Rule30/PentaPostBell.lean) is a deterministic detector with `m` states, running on every tick with no external counter. It changes state and may ring on each input bit. A single ring at any time counts as success.

Suppose it rings on some length-`n` input with `n ≥ m`. Before `A` it has the same history on every such input. From that point, any reachable alarm has a path of at most `m` readings, by deleting loops of repeated states. The free payload realizes that path. Consequently [Bell.cylinder](../../../Rule30/PentaPostCylinder.lean) gives a suffix of length `m` and one tick before `A+m` when **every** input with that suffix rings. There are `2^(n-m)` such inputs. If the original alarm was already before `A`, all inputs ring together.

For the one-rule example, a bell has to ring on the all-zero word. With `m<n`, the forced family contains a word beginning with one. That word keeps a high forever, so the ring is false. This argument imposes no deadline on the original alarm.

[**Bell.quiet**](../../../Rule30/PentaPostQuiet.lean) gives a different consequence for any fixed program. If all length-`n` inputs stay quiet until `A+m`, they stay quiet forever. Thus a detector cannot realize a calendar that always waits until after loading but must eventually report a one on some word of that length. [Literal.pulse_calendar](../../../Rule30/PentaPostQuiet.lean) applies to the five-phase calendar on unrestricted raw words longer than its first command index, with `n ≥ m`. It makes no assertion about correctness restricted to genuine two-counter encodings.

## If a free absolute clock is supplied

A different [reader](../../../Rule30/PentaPostReader.lean) can use the length and absolute tick for free. Its update may depend on both. [Literal.east](../../../Rule30/PentaPostReader.lean) embeds the [delayed high witnesses](../post_meter/README.md) inside the actual payload, so this reader cannot always predict site `k` at tick `d+k` from the station through tick `d`, for any fixed `k>0`. Pairing the reader on a word and on its extension by one leading low also rules out an online inverse. With a common initial state at each length, [Literal.payload and Literal.exposures](../../../Rule30/PentaPostRaw.lean) rule out a fixed number of states for either emitting the incoming original payload bit or translating to the first common path exposure at every payload tick. These are per-tick reconstruction limits.

## Replay

```sh
python -m research penta_post_bell
python -m unittest discover -s tests -p 'test_penta_post*.py'
```

The replay directly computes site-zero light cones for all 32 words of length five with the one-rule header. It enumerates all 256 two-state bells with initial state named zero. Of these, 226 already ring on an immortal word. The other 30 stay quiet on all words through the first two payload samples. The Lean theorem extends that quiet to every future tick.
