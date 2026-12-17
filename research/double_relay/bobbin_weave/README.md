# Arbitrary word sweeps in eight cyclic-tag phases

A single eight-phase cyclic tag program can run the following
[transducer](../../../Rule30/DoubleRelayBobbinWeaveModel.lean) repeatedly.
The tape is any finite binary word. A bit p selects the instruction
for an entire sweep.

1. Start a scanning bit q at p.
2. At each old letter a, emit the word `out(p,q,a)`. Then update
   q by XOR with `delta(p,a)`.
3. Use the concatenated outputs as the next tape and the last q as
   the next p.

All eight output words and four update bits are arbitrary. Empty
outputs and variable lengths are allowed. The two possible updates
for each (p,a) are keep and toggle. The [compiler](../../../Rule30/DoubleRelayBobbinWeaveCompiler.lean)
proves exact tape and phase at every sweep and equivalence of
eventual exhaustion. This is a source-level construction.

## Where the instruction comes from

The global bit p is represented by actual tag phase 4p. Use records

| Code | Bit 0 | Bit 1 |
| --- | --- | --- |
| X | 10000000 | 01000000 |
| A | 00100000 | 00010000 |

A spacer S is 0000. Start with the tape in X records.
Each sweep takes two complete [tag generations](../../../Rule30/DoubleRelayBobbinWeaveRun.lean).

* Phases 4p and 4p+1 read X letters and append a branch. The branch
  is the A encoding of `out(p,0,a)`, then S, then the A encoding of
  `out(p,1,a)`. Append one more S if `delta(p,a)=0`. Since every old
  X occupies eight bits, p stays constant at record boundaries
  throughout the first generation.
* The second generation starts in phase 4p. At phase 4q, a full A
  record produces its X letter when q is 0 and nothing when q is 1.
  These rules occupy phases 2,3,6,7. Each S advances the head by four
  without an append. Exactly one branch emits its word and the number
  of spacers determines whether q changes.

The first generation takes eight commands per old letter. The second
takes eight per A and four per S. No phase reset, intermediate edit,
external iteration limit or predicted instruction is supplied.
`Machine.reached` counts individual binary commands. `Machine.terminal`
also covers runs that become empty in the middle of a sweep.

## A growing binary tape with aperiodic instructions

[Prefix](../../../Rule30/DoubleRelayBobbinWeaveExample.lean) chooses
`delta(p,a)=a`. Emit the bit `p XOR q XOR a`, followed by two zeros
at p=0 or four zeros at p=1. Each sweep writes **every prefix parity**
of the old word, spaced by three or five. The new global bit is p
XOR the parity of all old letters. For example, from p=0 the tape
11011111 produces the next 24 global instructions

    11010010 11011111 10010010

For any fixed starting p, the next n global instructions distinguish
all n-bit tapes. [Prefix.full](../../../Rule30/DoubleRelayBobbinWeaveFull.lean)
proves every length-n instruction word has exactly one such input.
The branch sequence on **every** input containing a 1 is
[not eventually periodic](../../../Rule30/DoubleRelayBobbinWeaveAperiodic.lean).
The tape grows by at least 3× each sweep. Every nonempty tape runs
forever, so this example alone gives no hard exhaustion problem.

The proof compares two equal-length tapes. While their global bits
agree, they use the same spacing. Agreement of the next bit says
their XOR has even parity. Running XOR therefore has finite support
on their difference, with the sequences extended by zeros. In the
polynomial representation over the two-element field this removes
one factor of 1+x. [Odd spacing](../../../Rule30/DoubleRelayBobbinWeaveOdd.lean)
preserves the multiplicity at one. Agreement for n steps would
require n factors in a polynomial of degree less than n. Lean proves
the equivalent statement directly on sequences in
[Parity](../../../Rule30/DoubleRelayBobbinWeaveParity.lean),
[Words](../../../Rule30/DoubleRelayBobbinWeaveWords.lean) and
[Read](../../../Rule30/DoubleRelayBobbinWeaveRead.lean).

Adding leading zeros preserves the control sequence. Equal future
instructions from two different rounds would force identical words
after padding the shorter tape on the left. But the distance from
the first 1 through the end grows strictly. This proves aperiodicity
and bounds the wait for a distinguishing bit by the sum of the two
current tape lengths.

## Halving and a selected residue

[Track](../../../Rule30/DoubleRelayBobbinTrack.lean) always toggles q. At p=0
it copies even indices and skips odd ones. At p=1 it skips even indices
and substitutes on odd ones, using 0 → 0 and 1 → P for any fixed P.
Let M = 2^(h+2) with h ≥ 0, and let the initial length be M·t+M/4.
After h exact halvings the tape has 4t+1 letters. One more even-index
pass leaves 2t+1 and switches to p=1. Its next pass returns p=0 and
writes the substitution of precisely the old bits at
`M*j+M/2` for 0 ≤ j < t. `Track.terminal` proves eventual exhaustion
equivalent to exhaustion from this output. An [all-zero tape](../../../Rule30/DoubleRelayBobbinTrackZero.lean)
of any length empties from either starting phase.

## Replay and inverse

```
lake build Rule30.DoubleRelayBobbinWeaveAperiodic Rule30.DoubleRelayBobbinTrackZero
python3 -m unittest discover -s tests -p test_double_relay_bobbin_weave.py
python3 -m research double_relay_bobbin_weave 11010010 --extra 16
```

[Machine.replay](double_relay_bobbin_weave.py) executes both generations
one raw command at a time and compares the results with the transducer.
For longer prefixes `initial_word` and `instructions` avoid building the
exponentially growing tapes. Write R(y) for the current tape polynomial
at x=1+y, with its first bit the constant coefficient in the x basis.
For spacing d, width n, old parity e and z=(1+y)^d+1, the new
polynomial satisfies

    z R_next(y) = R(z) + e (1+z)^n

over the two-element field. Each sweep loses one coefficient of precision.
In reverse, the odd integer d has a multiplicative inverse modulo a
power of two at least as large as the desired precision. Substituting
the corresponding inverse power of 1+y recovers R one coefficient
at a time. These polynomial routines are Python implementations
checked against direct sweeps. The bijection and the literal program
simulation are proved independently in Lean.
