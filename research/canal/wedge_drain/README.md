# Four generated fields for Wedge

The two-appendant cyclic tag program `(10, 0)` has a family of inputs
that realizes every four-bit input to [Wedge](../wedge/README.md).
Exactly one case writes forever. All 15 others empty. There is no flag
in the program telling it which case to select.

For any `n ≥ 0`, use `r = 2n + 3`. Concatenate the four blocks selected
by independent input bits, then `(10)^r 0`. Start on appendant zero.
Each original high emits its phase's appendant and a low emits nothing.

| Bit | Initial block at 0 | Initial block at 1 | Generated at 0 | Generated at 1 |
|---|---|---|---|---|
| a | 010101 | 100100 | 000 | 100 |
| b | 0101011000 | 1010010000 | 00010 | 10100 |
| c | 011000 | 100100 | 010 | 100 |
| d | 100100 | 010101 | 100 | 000 |

All four blocks have even length. At each step `28 + 2j`, for
`0 ≤ j < r`, a high is consumed and a fresh pair `10` is appended.
After `K = 29 + 2r` steps no original symbol remains. The queue begins
with the 14 generated symbols in the last two columns and continues
with `(10)^r`. Its next appendant is number one.

Read offsets **11, 9, 6, 0** from that head. These four values are
`¬d, ¬c, ¬b, a` in west-to-east order. Precisely `1111` gives the
quiet contact `0001`. For the proof, one further full turn replaces
the pair suffix by `r` zeros. A second consumes all those zeros and
only their odd parity matters. The remaining 16 states are finite.
One is phase zero with `1010`, which repeats after two pops. All others
empty within 32 additional pops. Emptiness is absorbing, so the repeating
case cannot have emptied during an earlier turn.

## Proof boundary

[Source](../../../Rule30/CanalWedgeSource.lean), [writes](../../../Rule30/CanalWedgeWrite.lean),
[passes](../../../Rule30/CanalWedgePass.lean) and
[outcome](../../../Rule30/CanalWedgeOutcome.lean) prove the source classification
for all `n`. [Contact](../../../Rule30/CanalWedgeContact.lean) proves an exact
heartbeat break at every downstream station **if** a ready Wedge receives
the four values. This implication alone supplies no wiring. The offsets
are logical queue indices. Their physical spacing still needs justification.

Run `python3 -m research canal_wedge_drain` for the smallest instance. The
[tests](../../../tests/python/canal/test_canal_wedge_drain.py) use direct symbol pops until
first empty or repeat, then separately replay the receiver. Neither
simulation is a premise of the Lean proof.
