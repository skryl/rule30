# Binary tables for the entire Rule 30 starting row

A small acyclic program can print one bit of the initial row given
its address. It resets between addresses, has no access to the orbit,
and does no work after time zero. Even the bits **between** the input
switches can be printed this way.

| Representation | Prediction on the specified template | Reduction |
| --- | --- | --- |
| Explicit command bits | NC¹-complete | Nonuniform projections |
| Binary tables, most significant address bit first | P-complete | Logspace many-one |
| Binary tables, least significant address bit first | PSPACE-complete | Polynomial-time many-one |

These classifications apply to both command tables and **whole-row
tables** with the timed readout below. Whole-row tables with the
wrong template are rejected. Removing this validation and allowing
arbitrary rows preserves the respective **lower bounds**. The upper
bounds for the table problems use the template.

The physical row and the clock grow exponentially in the number of
address bits. For ordinary prediction given the **explicit** light
cone, our bounds remain [NC¹-hard and in P](UNIFORM.md). These
finite calculations have a prescribed end. A universal halting
construction needs to work without such a bound.

## What the table does

Fix a start state. At each address bit choose one of two transitions
from the current state to the next layer. Every layer, transition and
output bit is listed explicitly. The last state supplies a bit.
This is an ordered binary decision diagram with one layer for each
bit, including leading zeros. Both versions emit addresses in
**increasing numerical order**. Only the order of testing bits
within each address changes.

With m address bits, the command version prints N = 2^m bits.
The 36-cell starter and two fixed 9,586-cell fields are given in
[the installer](../../bobbin/logic_return/bobbin_logic_return_tail_prime_finger.py).
For command i the only cell that varies is at site −6591−9586i,
and it holds exactly the supplied bit. Append one fixed zero field.
All remaining cells are blank. Read one cell at

* tick 12 + 6780(N+1),
* site −23 − 2806(N+1).

A translated copy puts the answer at zero. [Lean verifies this rule
for any bit sequence](../../../Rule30/ComplexityBinaryCode.lean).
Starting at label 2, the two transitions on labels 0 through 4 are
`12403` and `12430`. The answer is one iff the label **after** the
zero field is 2.

## Two hardness proofs

Use the [four-letter reductions](ADDRESSED.md) up to, and excluding,
their CABB ending. Replace each letter with the following octet.

| Letter | Commands |
| --- | --- |
| I | `11101110` |
| A | `11100010` |
| B | `11101000` |
| C | `01101010` |

Relabel the original states 0,1,2,3,4 as 0,3,2,4,1. Each octet
implements the specified transformation on **all five** relabeled
states. The start stays at 2. For the compiled functions, false
ends at 2 and true ends at 1. The final zero field sends these
to 4 and 2, respectively.

Round each radix up to a power of two. On an out-of-range digit
remember a permanent invalid flag and emit the octet for I,
including when a later digit names a constant. The valid addresses
retain their order. [The padding proof](../../../Rule30/ComplexityBinaryPad.lean)
shows why inserting those octets preserves the product.

* **High bit first.** For a layered circuit of depth d, inspect
  four address bits per gate, two for the final three-letter
  table, and three to select a bit of the octet. This is m = 4d+5.
  The [circuit theorem](../../../Rule30/ComplexityBinaryHigh.lean)
  permits arbitrary wire sharing. The source is the P-complete
  [circuit value problem](https://doi.org/10.1145/990518.990519).
* **Low bit first.** For a quantified Boolean formula, first
  remember the three octet bits. Read k bits selecting a matrix
  slot, then four per quantifier, innermost first. Use the least
  k such that 2^k covers the matrix program. With q quantifiers
  this is m = 3+k+4q. The [quantified formula theorem](../../../Rule30/ComplexityBinaryLow.lean)
  applies to every prefix. Fully quantified CNF is PSPACE-complete.
  Balance the matrix to logarithmic depth before the
  [polynomial-size slot construction](ADDRESSED.md#low-digits-first).

Splitting a digit table into bit tables requires just its original
state, a partial digit, an octet index, and the invalid flag. A partial
digit ranges over fewer than twice as many choices as an explicitly
tabulated digit. Each transition follows from the old table and
these indices. The reduction can print all such states, with no
need to discover reachable ones. This preserves logspace generation
for circuits and polynomial time for quantified formulas. The
[executable compiler](binary.py) omits unreachable states.

For the upper bounds, processing high bits first fixes entire
contiguous subwords. Store a five-entry map for each state, starting
with the output bit's transition and composing both child maps in
address order. This is polynomial time. In either direction,
enumerating addresses with one counter and updating the register
uses polynomial workspace. For explicit command lists use a balanced
product. The [unsigned tree compiler](UNIFORM.md) tests return
to label 2 in 18 × 4^d bits at depth d. Pad to N = 64 × 4^d
commands with identities. For the timed test include the fixed
final zero in the padding, so its total length is N+1−18 × 4^d.
For the alarm compile the complement and use N−18 × 4^d instead.
Both lengths are at least 46. They can be made up of blocks of
five zeros and copies of the I octet, all ending in zero. Indeed
choose between zero and four octets to match the residue modulo
five, then use zeros. This keeps every variable uncomplemented.

## Printing raw cells instead of commands

Let a whole-row table use m+15 bits. Its output for j occupies
site −j. Sites outside this interval are zero. Require the starter,
fields, final zero field and zero padding specified above, allowing
any values at the N input pins. The [cell theorem](../../../Rule30/ComplexityBinaryRow.lean)
proves the interval fits even when m=0 and proves the orbit answer.

Here is how to turn a command table into a whole-row table in
either bit order. Write W=9586 and P=6591. Maintain three comparisons
of j against 36, WN, and 36+W(N+1). Update each on the first
different bit for high-first order or the last different bit for
low-first order. Given the comparisons and r=j mod W, the template
is fixed except when r=P and j<WN.

**High bit first.** Perform long division by W. At each step use
the remainder and the next bit to get the next quotient bit and
remainder. Ignore the first 15 quotient bits. Feed the last m to the
command table. At a pin this gives exactly the correct index i.
The remainder gives the template position everywhere else.

**Low bit first.** Save the low bit a of j. Start c at 3295.
For each of the next m address bits b choose the unique digit d
satisfying

~~~text
c + 4793 d = b + 2 c'
~~~

and feed d into the command table. Replace c by c'. This works
because 4793 is odd. The carry stays between 0 and 4792. After
m steps let i be the number represented by those m chosen bits
and h be the remaining 14 address bits as an integer. Then

~~~text
j = 6591 + 9586 i + (a − 1) + 2^(m+1) (h − c).
~~~

This gives the required residue r. If j is a pin then a=1,
and the unique solution modulo 2^m is its index. For the fixed
cells the command output is ignored.

Both constructions multiply table width by at most a constant.
The constant can be large. The multiplier 2^(m+1) modulo W can be
computed by m+1 modular doublings. The product states and all their
transitions can be emitted with logarithmic workspace. The
[whole-row implementation](patch.py) also includes the following
recognition algorithms.

* High-first tables can be paired with the remainder and comparison
  states in the same order. At a pin use the corresponding command
  map. At a valid constant use the identity. Reject any reachable
  leaf with an incorrect constant. Compose the remaining maps and
  apply the final zero. The state count is still polynomial.
* For low-first tables stream the entire row, checking each required
  constant and applying each command in turn. Only the counter,
  current table state and label need to be stored.

In particular the upper bounds do not require the predictor to be
handed the original command generator. The same bounds hold if
correct template membership is a promise.

## A second observation using a fixed physical alarm

The two Lean reduction theorems also provide a separate installation
of the same command bits. Skip the last zero and use the
[stationary receiver](../../../Rule30/BobbinLogicTailPrimeRotorCap.lean).
The word `010100011111001` occurs at sites 0 through 14 at some
time iff the final label differs from 2. On false compiled inputs
it never appears. A fixed pattern suffices, with no external clock.
For arbitrary commands this criterion can differ from the timed
one. On the two source reductions the possible labels are 1 and 2,
so both criteria give the same answer.

The complexity classifications for **command tables** also hold for
that occurrence question, changing just the final label predicate.
The receiver has a length-dependent guard prepared by inverse
evolution. The **whole-row table** construction above is for the
timed installation only. We have no corresponding small table for
the guard.

A [second whole-row template](RACE.md) uses just one extra cell beside
an uncapped receiver. Both complexities hold for the first of two
fixed words on sixteen sites. This observation needs no supplied time
and makes no claim about later matches.

## Reproduction and scope

~~~sh
make orbit_fast hidden_tile_pin
python -m unittest tests.python.general.test_complexity_binary tests.python.general.test_complexity_patch
python -m research.general.complexity.binary 0 --compact --stream --run --watch
python -m research.general.complexity.binary 1 --compact --stream --run --watch
python -m research.general.complexity.binary x all:x --stream
python -m research.general.complexity.binary x exists:x --stream
lake build Rule30.ComplexityBinaryHigh Rule30.ComplexityBinaryLow Rule30.ComplexityBinaryRow
~~~

The compact examples use the shorter valid identity padding from
[the address generator](addressed.py). With AVX-512 the first gave
a zero at tick 61,032 and no match through the cutoff. The second
gave one at tick 440,712 and a first match at tick 1,281,742 in its
separate alarm orbit. In both bit orders the full patch test checks
every cell for a four-command example and runs a pair of rows
differing in one bit through 33,912 ticks.

Lean checks the transformation products, grouped address expansions,
exact lengths, physical layout and answers. The [low-first divider](../../../Rule30/ComplexityBinaryDivision.lean)
and [high-first divider](../../../Rule30/ComplexityBinaryLong.lean)
prove the arithmetic that supplies a raw cell from a command address
table. The [full-row theorem](../../../Rule30/ComplexityBinaryEnd.lean)
combines these maps with both source reductions. The cost bounds,
conversion of grouped tables into individual bit transitions, and
complexity classifications use the reasoning above and standard
source results.
