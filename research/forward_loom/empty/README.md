# Empty-tape halting on every input of the four-slot pair program

`ForwardLoom.PairRead.Empty.exact` proves a stationary **0011** at sites
−2 through 1 occurs on some ordinary Rule 30 tick exactly when the
cyclic tag program **00, 11, empty, empty** reaches an empty tape.
The proof uses `CTS.halted` on every finite binary tape. For an n-bit
input, `timing` gives the first hit at 43472n+43488 on a positive and
excludes the word forever at this site on a negative.

This is a second encoding of the table from [Pair](../pair/README.md).
The station is unchanged. The input commands are different. The
marked-one question and tape exhaustion can vary independently, as
proved in `allOutcomes`.

| Initial tape | Slot 2 reads one | Tape empties |
| --- | --- | --- |
| empty | no | yes |
| 001 | yes | yes |
| 0100 | no | no |
| 0110 | yes | no |

## Why the decisions are finite-state

An initial source pass writes only 00 pairs from slot 0 and 11 pairs
from slot 1. The next pass starts in slot n modulo four.

* At odd slots a 00 disappears. A 11 becomes 11 at slot 1, or 00 at
  slot 3. Give 00 weight one and 11 weight two. Each nonempty pass
  decreases total weight, except a lone 11 in slot 1. That exception
  moves to slot 3 and then loses weight. All odd starts drain.
* At even slots the only pair that writes is a 11 at slot 0. It
  produces 0011. If any such writes occur, the new pass begins with
  copies of 0011. Starting in slot 0 consumes them all. Starting in
  slot 2 restores the entire nonempty tape and phase every four ticks.

The physical three-state [Switch](../switch/README.md) register
first searches for such a surviving pair. A fixed reset indexed by
the word length modulo four then keeps a certain halt, or starts a
second pass which tracks the slot after each generated pair. A final
map selects the reporting state. Each input visit uses just the
literal bit and its index modulo four. The installer never runs the
source or counts generated pairs. The two visits are encoded using
inverse preparation, so isolated initial input wires are not claimed.

## A diagnostic at every generated-pair boundary

Write 0100 followed by b000 for each bit b of an arbitrary word uv.
Let N be that entire input length and let h(u) count ones in u. The
first pass writes 11 followed by h(uv) copies of 00. The initial 11
pair then writes 0011. At source tick **N+2+2h(u)** the tape is exactly
h(v) copies of 00 followed by 0011. Its slot is 2 if h(u) is even,
0 if odd. After the final 00, this same 0011 either cycles forever or
empties in four steps.

At Rule 30 tick **312(N+5+4|u|)** a single site, `sensor u v`, is one
exactly for source slot 2. Flipping that single bit in a separate
diagnostic run reverses the eventual alarm for every u and every v.
`witnesses` proves the source tape, physical slot indicator, ordinary
alarm and diagnostic together. `terminal` proves both terminal source
behaviors. The original orbit has no intervention. Neither the source
time nor its slot is read by the detector.

Import `Rule30.ForwardLoomEmptySignal`. For independent replays run

```
python -m research forward_loom_empty 01001000 --register-only
python -m research forward_loom_empty 0100 --edit 0
```

The second run reverses the silent cycle and first reports at 217376.
Python samples finite light cones. The unbounded claims are Lean
theorems. This solves tape exhaustion for a specific finite-state
decision problem. It gives no general queue simulation and leaves
universality open.
