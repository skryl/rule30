# Reading a repetition count at the optimal rate

Fix any number T of complete sweeps. There is one finite sequence W
of high residues for the [original five rules](../../forward_loom_bobbin/fifo/README.md)
with the following property. Put n copies between **any** fixed left
and right words, and start at **any** rear cursor. The sequence of rear
cursors through each sweep t ≤ T determines exactly

    n modulo M(t),      M(t) = 5^(t − floor(t/3)).

Sweeps 1, 2, 4, 5, 7, 8, … distinguish the next base-five digit as
long as the previous digits agree. Sweeps 3, 6, 9, … reveal no further
digit. There is no supplied schedule or auxiliary controller. Empty
left and right words work.

Conversely, **every** W at **every** date has this period in n. Even
if only the cursor at the final date is compared, the common periods
over all installations are precisely the multiples of M(t).

The block W may depend on T. Whether a single block attains this rate
indefinitely remains open. The reads are changes to the real source's
write residue at successive sweep boundaries. They do not prescribe
a halting test, simultaneous command times, or any Rule 30 readout.

## A six-high block

Take W = `112243`, cursor 0 and empty flanks. Each digit r here means
a high at offset r in a five-bit slot, so one copy occupies 30 bits.
At installation append p zeros for starting rear cursor p. With p = 0,
the cursors from installation through sweep five are as follows.

| Copies | Initial | 1 | 2 | 3 | 4 | 5 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0   | 0 | 0 | 0 | 0 | 0 | 0 |
| 1   | 0 | 1 | 2 | 4 | 1 | 1 |
| 5   | 0 | 0 | 1 | 3 | 1 | 1 |
| 25  | 0 | 0 | 0 | 0 | 1 | 0 |
| 125 | 0 | 0 | 0 | 0 | 0 | 3 |
| 625 | 0 | 0 | 0 | 0 | 0 | 0 |
| 750 | 0 | 0 | 0 | 0 | 0 | 3 |

There are 625 distinct histories. The last cursor alone has only
five possible values. The same 625-way distinction holds with arbitrary
fixed flanks and cursor, and for either of the other seeds `004341`
and `143442`. See [RadixSix](../../../Rule30/BobbinLogicRadixSix.lean)
and [RadixResult](../../../Rule30/BobbinLogicRadixResult.lean).

## How the copies evolve

The state is a rear cursor and a word of high residues. A high at
3 advances the cursor by one and emits no high. At 0, 1, 2, 4 it
emits respectively the offsets (0), (2), (1), (2,3) relative to the
current cursor, leaving that cursor unchanged. Write

    jump(W) = count3(W) mod 5,
    mass(W) = length(W) + count4(W) − count3(W).

If the jump is zero, each copy sees exactly the same entering cursor.
Replace all n copies by n copies of their common child. Otherwise
write n = 5q+d. A group of five copies sees all five cursors and
restores the entering cursor. Replace the group by a single block C,
retain q copies, and place the remaining d copies' descendants ahead
of the right flank's descendants. This is one exact sweep. Its output
cursor distinguishes the five values of d.

[RadixBalance](../../../Rule30/BobbinLogicRadixBalance.lean) gives

    length(C) = mass(C) = 5 mass(W),
    count3(C) = mass(W).

A second consecutive split is possible precisely if mass(W) is
nonzero modulo five. Then a third consecutive split is impossible.
Hence no t sweeps can read more than t − floor(t/3) digits. In fact,
for every offset d, the *entire* state on inputs d + M(t)n at t has
the form of a common new cursor and new flanks with n copies of one
new block between them. The literal binary queue one sweep later
also has this repeated form. This is [Radix.affineRaw](../../../Rule30/BobbinLogicRadixResult.lean).

The uniform upper bound can be attained in two different senses.

* [Radix.sharp](../../../Rule30/BobbinLogicRadixSharp.lean) uses
  independent delays and suffixes. A putative universal period at
  t must work at every earlier date, hence on every possible incoming
  cursor history. The [sharp action exponent](../logic_branch/README.md)
  forces divisibility by M(t).
* [Radix.saturated](../../../Rule30/BobbinLogicRadixUniversal.lean)
  gives a single block attaining all the distinctions through T.
  This statement uses the history of endpoints. It works without
  flanks even if the initial cursor is fixed.

## Making all histories attain the bound

Consider a word W acting on a list of t successive entering cursors.
The output is the list of exiting cursors. Concatenation of words
composes these actions. The target is a W whose action has period
M(t) on **each** such list.

A word with nonzero jump and mass modulo five cycles through all
25 ordered pairs of leading cursors. After 25 repetitions the leading
three cursors are restored. It suffices to analyze the five triples
00j, since the pair 00 occurs once per cycle. For each of the three
six-high seeds, the child word below 00j after 25 copies has the
following pair of residues.

| j | Jump | Mass modulo five | Matching power |
| ---: | ---: | ---: | --- |
| 0 | 1 | 3 | `143442` |
| 1 | 3 | 3 | `112243` cubed |
| 2 | 4 | 4 | `112243` to the fourth |
| 3 | 3 | 1 | `004341` cubed |
| 4 | 4 | 4 | `112243` to the fourth |

These are [kernel-checked signatures](../../../Rule30/BobbinLogicRadixBasis.lean).
The actual children can be long and irregular. Matching the two
residues permits [independent finite-depth corrections](../../../Rule30/BobbinLogicRadixPatch.lean)
at those five triples, fixing the leading three cursors and every other
triple. Each correction takes effect only once per return. Thus, one
can build the next block using five already constructed actions at
depth three less. Raising one to a power coprime to five preserves its
period. The return multiplies that period by 25.

[RadixFull](../../../Rule30/BobbinLogicRadixFull.lean) proves this
induction for depths 3k+2. At such a depth the exponent is additive
across every cut, so maximal period there forces maximal period at
every smaller depth. On genuinely evolving queues, equality of cursor
histories with counts n and n+m would make m extra copies fix the
corresponding entering history, by cancellation of the right flank.
This proves the actual lower bound for all installations. See
[RadixRead](../../../Rule30/BobbinLogicRadixRead.lean) for the
per-sweep five-way distinction.

## What an unbounded halting test must do

For arbitrary fixed flanks and W, two positive high quotients with
opposite draining verdicts force every common lower digit to be read
first. On each such split with r copies present there are at least r
actual highs of residue 3. Reading k digits costs at least

    n + floor(n/5) + … + floor(n/5^(k−1))

such highs. All these sweeps and residual blocks are the same for every
replacement high quotient. [RadixTree](../../../Rule30/BobbinLogicRadixTree.lean)
proves the cost and the necessity.

Suppose the verdict as a function of n has no eventual period which is
a power of five. Each split then has at least one child whose verdict
still has this property. [RadixChain](../../../Rule30/BobbinLogicRadixChain.lean)
constructs a single nested chain of such children, with strictly
increasing split dates. This is a necessary condition. No example
of a fixed W and flanks satisfying its premise is asserted here.

## Reproduction

From the repository root run

```sh
lake build Rule30.BobbinLogicRadixResult
python -m unittest discover -s tests/python/bobbin -p test_bobbin_logic_radix.py -v
```

The tests include direct binary sweeps on all 625 residues, checks
of the signature table and the quotient transition, arbitrary flanks
and cursors, and an example where a single split consumes all the
data. The Python recurrence computes the evolution of a supplied
block. The existence proof at arbitrary finite depth is in Lean.
