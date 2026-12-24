# Five directions selected by a delayed pulse

One probe uses **five fixed departure directions** for any compiled
two-counter table. At a contact, two adjacent Rule 30 sites report
whether to halt. If the state is live, the reader waits for one high
bit on one of five lanes. The pulse's position supplies the additive
part of the update. Its lane selects the next direction.

The reader never decodes a label, multiplier, residue or register
value. After startup it repeats the same four actions.

1. Read the first pair different from 11. In near, far order, halt on
   01 and continue on 10.
2. Follow the common delay path. Take the first lane pulse.
3. Carry just the lane choice back to the external reference.
4. Leave in that lane's direction. Read pairs until the next split.

The probe still must recognize **one external line** during the return.
A specific nonhalting input below gives a spurious first-split 01 if
the probe passes that line. The delayed pulse is part of the periodic
western stock. The front selects where to start looking. No signal
inside Rule 30 has been shown to make the return decision.
[The finite-state lower bound](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL_FENCE.md)
now rules out selecting that turn by inspecting a bounded
neighborhood all the way along this return.

## Why five directions suffice

Write j = d q + r for the current argument. An active instruction maps
it to n = a q + b. The [accelerated compiler](TWIN_GATED_BUNDLE_CHAIN_SPINE.md)
has only five different ratios between a and d.

| Action | a / d | Lane h = 42 d / a |
| --- | --- | --- |
| Increment Y | 21 | 2 |
| Increment X | 14 | 3 |
| Take either zero exit | 7 | 6 |
| Decrement X | 7 / 2 | 12 |
| Decrement Y | 7 / 3 | 18 |

For each installed command put one high at delay w = h b − 42 r.
This is positive and less than 1152 d. The key identity is

```text
h n = 42 j + w.
```

The reader has no counter for w. Its arrival point at the first high
already includes the required displacement.

## Stock, motion and the external line

Use (tick, ray) coordinates. The physical site is 408 + tick − ray.
For d fixed, set

```text
T = 24000 d       P = 42 T         D = T (d + 1)
B = 42 D          C = P d          S = D + 20
W(R,A) = (370290 R + 15 A, 543348 R)
```

Each frame uses G = 3 as in [Flash](TWIN_GATED_BUNDLE_CHAIN_ESCORT_FLASH.md).
The program period is C frames. The initial front has C i units,
with i the positive initial argument. At any argument j ≥ i the
contact frame is R = B j − C i. In that frame the stored bit flags
a terminal state. For live states, frame R + S w + h contains the
command pulse. The other lanes and earlier positions read zero.
No two slots conflict. The frame number modulo T gives 20 w + h,
and removing the slot offset before dividing by P recovers j
modulo d. Stop positions use w = h = 0.

The first contact for i is the first split starting at the guard
offset (31665, 46413) with stride W(P,C). At each true contact, the
near cell is at W(R,C i) plus that same offset. The far cell is one
site west. From the contact frame origin the delay path samples

```text
W(S m + h, −40 m) + (0, 45410)
```

in increasing m starting at one, with h in lane order. These reads
fit in the forward light cone. The first high is exactly (w,h).

Relative to the same contact frame, the return now follows

```text
W(S w + k, −40 w − 2 k),   k = 21, 22, ...
```

The first correction allows time for the last lane test. Each further
stride takes 370260 ticks and moves 173088 sites west. The reference
through the starting origin follows W(1,−1), or 370275 ticks for
173073 sites west. Any straight line through the origin and a proper
positive return has this slope.

Every attempted return has a valid physical front, holding 40 w + 2 k.
The reference crossing is unique at k = B j + (D − 20) w. Here the
front contains 2 D h n units. Depart with stride W(21 − h,h) and
sample the guard relative to those points, beginning at the crossing.
The surplus falls by h per step. The first split comes after 2 D n
steps, exactly at n's contact.

## A false positive on the same orbit

Extend the return by h B more steps, then take the normal departure.
The surplus still drains exactly, but the first split reports the
state at **n + 42 − h**.

Use the [four-label example](TWIN_GATED_BUNDLE_CHAIN_ESCORT_FLASH.md)
with X = 2 and Y = 1. It decrements X successfully twice and then
increments Y forever. Its input is 576, lane 12, delay 1452.

| Return count k | Next argument | Pair |
| --- | --- | --- |
| 369273570960 | 2137 | 10 |
| 376531170960 | 2167 | 01 |

The second path's 01 occurs on the original nonhalting orbit at
tick 361471521196831665, near site −168929252303630340. Only the
reader changed course. Thus neither a first split nor a valid front
alone certifies that the path is genuine.

## Scope and checks

For the fixed 719-label interpreter, d = 4314. The western period
is 10192926356331264000 cells. All inputs share it and the eastern
zero background. The extra space trades for fewer directions and
removes the 53-bit instruction decoder of Flash.

The Lean namespace `Escort.Dwell` includes `law`, `tested`, `find`,
`returns`, `quantity`, `contact`, `signal`, `detector`, `required`,
`allReady`, `target`, `falseAlarm` and `dates`. The detector equals
CM2 termination with the stated reference and probe. It leaves
intrinsic Rule 30 universality open.

The native check uses a short three-frame delay stride on one loaded
row. It observes the live guard followed by two low pins and one high
on lane 6. The complete large-coordinate paths are checked separately
by arithmetic and by proof. The native check does not simulate the
full interpreter or the long false-positive run.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellExample
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell
```
