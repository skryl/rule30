# Offset

A single input length can now give exponentially many distinct
first missing pulses, each preceded by a genuine generated Queue
mark. The receiver stays at site 2. It follows the same primitive
11-tick word on every input until a high is missing. The spatial
word 0011 at sites −2 through 1 first appears one tick later.
Every unmarked input in the family keeps writing, maintains the
rhythm forever and never shows that spatial word.

The change from [Square](../square/README.md) is a
translation in time. All positive cases at one length mark at the
same source command. Their ordinary elapsed Rule 30 times differ.
They reach exactly the same physical row at their respective
generated contacts. There is still a single prepared candidate
command per length. The later trials compare data bits.

## A raw flag for each right-hand writer

Write d = n+1, m = 2d³ and L = 14(23d³+2). The existing family has
a common run of m right-hand U frames beginning at source position
b = 14(21d³+1). Each has 14 bits and a high at offset 7. Choose
any m-bit word. Set offsets 4 and 9 in each frame to its flag.
These two unmarked commands append nothing. Every generated tape
after the first L commands is unchanged. The fixed raw period is
P = 2^28. The Queue launch rank increases by

    Δ = 2^(3b) (2^13 + 2^28) Σᵢ flagᵢ 2^(42i).

The ordinary physical shift v = PΔ is a multiple of 11. Let t be
the original Square contact time and s the first missing pulse
on its positive. The new dates are t−v and s−v. The shifted moving
tap starts v cells farther east, so its position at contact stays
fixed across all flags. A first missing high at date u recovers
the flags by dividing s−u by P times the fixed spacing, then
reading the low bit of each base-2^42 digit. Thus a positive has
2^m possible first-loss dates over all flag choices. Knowledge of
the length is sufficient for this decoder.

For every date the same unmarked high decoys reach the same site.
Each such contact has no valid nonempty Queue parse there. An
actual later operand pair kills the high. The earlier 19-cell
comparison windows agree with the positive windows. At the veto
the western half through the register differs by one cell.
Flipping either operand there restores the alarm. Flipping any
single operand at another trial leaves the oscillator intact
forever. On a positive, flipping the generated head or any single
operand at any trial prevents every future report. The open low
companion is restored by the moving-head flip.

For any requested number of distinct veto positions, generated
halvings and finite-state bound, one common length works for all
flags. Even a scanner chosen after seeing both the length and the
flags merges the positive with every ordinary negative from every
starting state if it respects that state bound. The collision is
on the original source words. It follows because the modified
right-hand suffix is identical on both sides.

## Installation cost

Offset clears the flag bits to recover the canonical Square tape.
It uses the same length-dependent complementary-column phase scan,
reference command formula and backward steering as Square, including
its large padded comparator count. The input supplies literal
operands and the raw launch rank. Then the installer advances that
entire canonical row by v ordinary Rule 30 ticks, where v reads
only the flags. No choice depends on the hit status of the supplied
input. The encoding gives a common finite interval with the same
periodic western half and blank eastern tail at each length. The
interval and the forward advance can both be enormous. This is a
deliberately prepared family with varying orbit origins. It leaves
open a uniform detector for an unknown sequence of mark candidates.

## Checks

Import `Rule30.WatchHeadCanalOffsetResult`. In namespace
`Rule30.SparseTag.Square.Offset`, use `works`, `generatedFirst`,
`generatedAt`, `advancing`, `continuing`, `inject`, `common`,
`positive`, `forever`, `intervention`, `essential`, `onlyRestore`,
`sameHistory`, `highDecoy`, `uniformSize` and `nonregular`.

    python -m research watch_head_canal_offset
    python -m unittest discover -s tests -p test_watch_head_canal_offset.py

The Python calculation uses the actual positive Queue payload and
large integer dates. At n = 1 the common first marked command is
3559, with 16 independent flags and 65,536 dates. The ordinary
contact uses 10,738 bits and the first loss uses 5,757,555 bits.
At n = 2 the corresponding figures are 11399, 54 flags, 34,825
bits and 22,215,045 bits. The tests also check every two-state
transition table at n = 3. A separate reduced sender replays each
ordinary tick through both detectors with shifts of zero and 11,
giving first losses at 26857 and 26846. The full physical coupling
and all-time conclusions are proved in Lean.
