# A single optional command pulse with arbitrary omissions

[Lean result](../../../Rule30/TrackLyricResult.lean) · [Timing interface](../../../Rule30/TrackLyricPort.lean) · [Replay](track_lyric.py)

[Aria](../../track/aria/README.md) uses three input-dependent timers on each
command. Lyric needs **one optional input-dependent pulse**. Three
background pulses now follow a single fixed calendar independent of
the table and input. There is a cost in elapsed time and, with full
delivery, the total number of pulses.

The alarm remains the 4,580-bit [Strike](../../forward_loom/b75_strike/README.md)
word at sites −4,976 through −397. The observer checks the same word
on every ordinary tick. Any number of missing optional pulses is safe
on a nonhalting input. On a halting input, suitable survivors guarantee
reports arbitrarily late.

**Still assisted.** The controller reads moving cells, keeps unbounded
timing and extent registers, and raises site −8 on the background and
surviving optional dates plus 19 ticks. The fixed calendar is sparse and
aperiodic. There is no autonomous generator for it here. A missing
optional pulse does not skip a queue operation. Missing background
pulses, extra pulses or arbitrary phase errors are outside the proof.

## Exact guarantees

The [same encoding](../../../Rule30/TrackAriaEncoding.lean) with fixed periodic
tails works for every two-counter program and starting configuration
compiled to the fixed eight-rule latch.

* [Safety](../../../Rule30/TrackLyricLoss.lean) holds for every deletion pattern,
  including deletion of all optional pulses. Each surviving pulse can
  have any delay from zero through the local scale T, in multiples of
  7·524288 ticks. Every report implies that the source halts.
* Completeness holds when every tail of each residue class modulo 40
  contains a surviving command. The same fixed word then occurs after
  every starting tick on halting inputs. The latch repeatedly reaches
  an eight-bit seed forty commands apart.
* For **every** function f on natural numbers, it suffices to keep only
  command indices n+40·f(n) as n ranges over the natural numbers. Choosing
  f(n) = n keeps every 41st command. Choosing f(n) = 2^n gives growing
  gaps. A practical sender needs an effective choice of f.
* For any ongoing cyclic tag table, the mechanism flags precisely the
  delivered commands with queue length at most ten. Interpreting that
  event as halting requires the latch theorem.

## The race

Let B = 524288, S = 7·2⁴⁰·B. At rank r ≥ 0 set

```text
T(r) = S · 2^(6·(r³ + 8r)).
```

Issue the following unconditional pulses. The final row is the only
one that depends on data.

| Pulse | Date | Date modulo 7 |
| --- | --- | --- |
| Start | 4 T(r) + 3 B | 6 |
| Gate | 2³² T(r) + 6 B | 5 |
| Finish | T(r+1) − 3 B | 1 |
| Optional | opening + 5 B + delay | 3 |

The first wait is rejected. Every subsequent gap is accepted by
Strike exactly when its residue modulo seven is 0, 1, 2 or 4.
Chronological [ordering](../../../Rule30/TrackLyricStep.lean) yields the
following alternatives, including the start of the next rank.

| Pulse order by residue | Gap residues | Reports |
| --- | --- | --- |
| 6, 5, 1, 6 | 6, 3, 5 | None |
| 6, 5, 3, 1, 6 | 6, 5, 5, 5 | None |
| 6, 3, 5, 1, 6 | 4, 2, 3, 5 | Two |

Each positive rank produces one word 978 ticks after the optional date
and another 978 ticks after the gate date. [All other ticks](../../../Rule30/TrackLyricFilm.lean)
are excluded. No report is produced by an absent pulse.

## Why every command fits

For raw input length n and maximum appendant length M, command k uses
rank r = n + M + k. Earlier ranks simply receive the background.
The controller scales [Duet](../../track/duet/README.md)'s launch age by
T(r) / 8^k. The sample on the moving ray supplies the next head. The
opening therefore equals T(r)(C+1), where C uses little-endian octal
digits 4 and 6 for the current queue. C is a proof invariant.

The raw queue has at most n + Mk ≤ r + r² cells. The next rank grows
fast enough for the latest possible optional event to precede the
finish pulse, including the allowed delay. At length ten or less,
C+1 ≤ 2³⁰. From length eleven the leading octal digit alone contributes
at least 2³². Thus every surviving optional pulse is before the gate
exactly for a short queue.

The three constant dates and any legal optional pulse leave the
calibration interval [T(r), 4T(r)] undisturbed. The [causality proof](../../../Rule30/TrackLyricController.lean)
shows that the finite history through the last head measurement
equals the actual assisted movie. No future delivery decision is
needed. In particular, missing optional pulses do not change later
head readings.

## East pickup interface

Every pulse date has the form i·524288. Translating the whole timeline
by 69,537 ticks gives the following proposed contacts.

| Site or event | Date |
| --- | --- |
| Raw pickup x = 168 | i·524288 + 69,108 |
| Normally low x = −8 raised | i·524288 + 69,556 |
| Strike word on acceptance | i·524288 + 70,515 |

[Port](../../../Rule30/TrackLyricPort.lean) checks the timing arithmetic and
proves that the pickup is later than the last head measurement. A
prearranged listening window between each start and gate would select
precisely the qualifying optional inputs. This is an interface. A
receiver that accepts every high would also accept ordinary late
inputs. No physical integration with East is claimed.

## Checks

```sh
lake build Rule30.TrackLyricResult
make orbit_fast preload_fast
python -m research track_lyric --raw
python -m unittest discover -s tests -p test_track_lyric.py
```

The raw option checks fourteen local Strike contacts. The astronomical
command dates are represented by exact coefficients and exponents. The
moving measurements use their proved recurrence. Tests also compare
small dates directly and check an independent cyclic queue under mixed
loss and jitter.

With editable payload 010 and 500 commands, input 00000 produces 180
word occurrences at full delivery. Keeping only every 41st command
and maximally delaying it leaves 13 optional pulses and two matches,
both in group 410. Input 00100 has no match in either experiment.
Removing all optional pulses leaves both runs silent.
