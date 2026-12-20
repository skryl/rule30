# Four contacts on a three-bit register

Three independently settable cells on moving rays carry two data bits A, B
and one selector S. Their physical sites at time `t` are `t+345`, `t+347`
and `t+348`. The gap is an internal cell. At each contact the rule is

```
if S is 1 then complement A
if S is 0 then complement B
complement S
```

The updates use the old S. Relative to every multiple of 34 the contacts
are at offsets 0, 6, 22 and 31. At 34 the entire 492-cell central strip
from ray 345 through ray 836 is restored, including the gap. This gives
the next four contacts on the same orbit for every cycle number. For
example, the raw A,B,S readings from initial 010 are

| Tick | 0 | 6 | 22 | 31 | 34 | 40 | 56 | 65 | 68 |
|---|---|---|---|---|---|---|---|---|---|
| A,B,S | 010 | 001 | 100 | 111 | 010 | 001 | 100 | 111 | 010 |

Both periodic tails have period 40,596. The finite middle part has 837
sites. The three raw data cells are the only sites that vary across all
eight initializations.

## Output on the same orbit

Watch the 17 sites beginning at physical site −1758 for either of two words.
The words in increasing site order are the low bits first of 26882 and
95575. The detector needs no clock input or access to the moving register.

* Initial 001 keeps the station silent forever, even as the register cycles.
* All other settings produce their **first** marker at tick 6081. Its first
  bit is the implication B → A. Both timings of the incoming pulse reach
  the same stationary window at the same time.
* In a separate causal test start at 001 and assign the pins after 612·n
  ticks, for arbitrary n. Every changed setting produces its first marker
  at the same physical station at tick 6081 + 2388·n. Only this test edits
  a live row.

The report concerns the initial register phase relative to its surrounding
clock. Merely visiting 001 later is different from **starting** at 001.
The alarm is a physical event. It leaves the selected four-contact cycle
running. This is a finite alternating controller. Selection follows a
fixed alternation after initialization. No unbounded program is certified.

## Verification

* [Rotor](../../../Rule30/HiddenFollowRotor.lean) verifies the 34-tick
  block and the autonomous contact law on every repetition.
* [RotorPulse](../../../Rule30/HiddenFollowRotorPulse.lean) checks the
  seven outgoing pulses and the complete history of their western clock.
* [RotorBoard](../../../Rule30/HiddenFollowRotorBoard.lean) proves the
  periodic tails, three-site loading and reference return.
* [RotorAlarm](../../../Rule30/HiddenFollowRotorAlarm.lean) proves silence,
  first marker, decoded output and late diagnostic.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_rotor 010 --diagnostic 5
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_rotor.py'
```

The AVX-512 replay sees the automatic first marker at 6081 and the
diagnostic first marker at 18021, each with first bit 0.
