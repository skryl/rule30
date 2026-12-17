# A Wicket release has one of three precursors

[Wicket](../wicket/README.md) · [TrackFront](../../track/front_cases/README.md) ·
[Independent replay](coupler_lead.py)

A returned [Lookout](../../flare/lookout/README.md) waits for the fourth cell to
go low. **One visit earlier**, the physical row already identifies
the release using exactly three possible eleven-bit words. All
three can occur after a real return.

Let a be the gate site with phase 2. Use ticks 11j from a ready
start. For j ≥ 1 suppose all visits through j have been high at
`a+3`. The next visit is low iff the current word at `a…a+10`
appears below. Bits run from west to east.

| Word | Packed value |
|---|---:|
| 01111111100 | 0x1fe |
| 01111111010 | 0x2fe |
| 01111111011 | 0x6fe |

The first round has [seven extra words](../../../Rule30/CouplerLead.lean).
After any previous wait the entire gate must be in state 14
before a low. In particular a high visit in state 10 cannot be
followed immediately by a low after startup.

## The physical gate

Fix `01111` at offsets 0 through 4 and a high at 6. The remaining
five bits select the following Boolean computation. Offset 5 and
offset 7 must both be high. Offsets 8 and 9 must differ. If 8 is
high, 10 must be low. Exactly when these conditions hold, the next
visit is low. The result is independent of every cell above 10.

At offset `i` with `i+14 ≤ a` and `a−i ≡ 1 mod 13`, the first temporal
010 ends `2(a−i)+18` ticks after the warning. A qualifying diagnostic
edit to that row suppresses this appointment and the next ten ticks.
A later report is possible.

For every warning the six sites 2, 5, 6, 7, 8 and 9 each suffice
as a single-bit veto. There are 157 change masks on the eleven sites
that keep the gate ready and high on the current and next visits
for all three inputs. Ten triples of sites admit every nonempty
subset of changes, including {5, 7, 9}. No four-site set has that
uniform property. The changes are separate diagnostic experiments.

## Ordinary computation on two literal inputs

Use a 22-site word of value `0x95a + 32u + 32768v` next to the
phase-2 background. Thus u and v are literal sites 5 and 15. The
eastern continuation is arbitrary. At tick 11, sites 8, 9 and 10
hold **NOT u, u and u XOR v**. The five-input gate tests them.

| u | v | Word after eleven ticks | Fourth site at tick 22 |
|---:|---:|---:|---|
| 0 | 0 | 0x1fe | Low |
| 0 | 1 | 0x5fe | High |
| 1 | 0 | 0x6fe | Low |
| 1 | 1 | 0x2fe | Low |

The first low is at tick 22 iff v implies u. With a = 14, site zero
then finishes its first 010 at tick 57. The other branch stays clear
through tick 67. Its eventual verdict depends on later activity.

Finite native replays from other initial words give all three
precursors after long waits. Start with `0101` followed by the bits
of the listed seed, least significant first, and zeros beyond.

| Seed | Warning | First low tick | First 010 end at zero |
|---:|---|---:|---:|
| 2377 | 0x1fe | 1111 | 1146 |
| 4885 | 0x2fe | 1936 | 1971 |
| 4375 | 0x6fe | 2101 | 2136 |

This exposes a decision on generated bits. A running compiled queue
would still have to drive these inputs with the correct timing and
keep every earlier warning from occurring.

## Proof and verification

[Transitions](../../../Rule30/CouplerLead.lean) · [Return](../../../Rule30/CouplerLeadRead.lean) ·
[Vote](../../../Rule30/CouplerLeadVote.lean) · [Edits](../../../Rule30/CouplerLeadEdit.lean) ·
[Counts](../../../Rule30/CouplerLeadChoices.lean) · [Timing](../../../Rule30/CouplerLeadResult.lean) ·
[Panel](../../../Rule30/CouplerLeadPanel.lean) · [Detector](../../../Rule30/CouplerLeadPanelResult.lean)

```sh
lake build Rule30.CouplerLeadPanelResult
python3 -m unittest discover -s tests -p test_coupler_lead.py
```
