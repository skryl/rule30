# From stored data to the next gate

Start Rule 30 from **any nonempty finite patch on blank tails**. The
[carry rays](../front/README.md) give an unbounded register. At each address
use either a raw bit or an [instruction selector](../instruction/README.md).
Sample every five ticks on the same clock at every address.

* The register is closed under one beat of ordinary evolution. Every bit
  toggles according to a function of the lower bits alone.
* Choose **any two lower addresses and any higher target**. A fixed
  setting of the other lower bits makes that target perform an AND-controlled
  toggle up to polarity. Every operand combination, old target and
  arbitrary finite assignment to later bits recurs on one orbit.
* A fixed XOR readout of changes of a single high selector can recover
  **any Boolean predicate** of the lower raw word. There is a unique
  mask of length 2ⁿ for an n-bit word. This last XOR is performed by
  the readout.

## A concrete gate

Take a single live cell at site zero. Read raw bits at addresses 0
through 7, an instruction selector at 8 and another raw bit at 9.
The selector determines whether the instruction on rays −26 and −25
uses the right data bit in its left output. These are right-moving
rays, so ray j is physical cell j+t at tick t.

Use addresses 0 and 5 as operands A and B, on rays −1 and −9.
Set address 1 high and the remaining lower controls low. Then the
change in selector 8 over one beat is `NOT (A AND NOT B)`. Here are
ordinary observations with the initial selector and address 9 both
zero.

| A | B | Tick | Selector five ticks later |
|---|---|---:|---|
| 0 | 0 | 2,310 | 1 |
| 0 | 1 | 1,830 | 1 |
| 1 | 0 | 1,675 | 0 |
| 1 | 1 | 235 | 1 |

These comparisons fix the specified logical values. Unobserved physical
cells may differ. In particular they give no faster-than-light
communication or claim that an isolated edit at −1 reaches −26 in five
ticks. The selector itself has a direct local meaning. On a controlled
instruction the left output depends on the right input. On an
uncontrolled one it is independent of that input.

## The closed register

Let f(t) denote the full register at beat t. Each address n complements
under a delay of 2ⁿ beats and repeats after 2ⁿ⁺¹. This holds both for
the raw cell and for the selector two cells to its left. It follows
that the first n addresses identify the phase modulo 2ⁿ. They visit
every word of length n exactly once per period.

Write D for binary time difference, so Dg(t) = g(t+1) XOR g(t).
For H(t) the value at address n, DH has period 2ⁿ. Thus it defines
a truth table on the n lower bits. This table gives the register
update at every beat, without consulting a higher address or storing
a separate clock. The formula holds for the full infinite vector and
every finite prefix. It also applies on a slower clock that preserves
a chosen lower two-instruction computation at every launch.

XORing the table over all lower assignments gives one, because H
complements after a complete lower period. Equivalently, the full
mixed Boolean derivative is one. Group the entries into four-entry
tables by varying any two specified bits. At least one such table
has odd weight. Its single exceptional entry gives the signs in

    new target = old target XOR z XOR ((A XOR l) AND (B XOR r)).

The same fixed context works for either old target and any higher
assignment. All these settings recur automatically. The proof gives
an existence test by finite enumeration for the context and signs.

## Reading any predicate

Let U = DH and N = 2ⁿ. Repeated binary differences satisfy
DᴺH(t) = H(t+N) XOR H(t), so Dᴺ⁻¹U is constant one. For a desired
function of the lower word, its value V over time has period N, hence
DᴺV vanishes.

Compute the constant Dᴺ⁻¹V. If it is one, XOR U into V to cancel it.
Continue with DU and a target of degree one lower. This triangular
elimination gives an exact expansion in differences of U. Expanding
each difference as an XOR of shifts gives the unique mask on the N
successive changes U(t), …, U(t+N−1). The mask depends only on the
reference orbit, the width and the desired predicate. It works from
every starting phase.

For example, the parity of the first three raw bits on the one-cell
seed is the XOR of selector changes at address 3 with lags 0, 1, 3
and 6. The same theorem strengthens the lag separation result for
[wide capture](../../general/capture/README.md). On a single wide-capture job any predicate
of the generated tuple is obtainable by a fixed XOR of successive
changes of its running register. The existing stationary detector
reads its designated capture value. Combining an arbitrary mask
inside the automaton remains open.

## Limits and checks

These are logical updates on calibrated phases of a triangular counter.
The proof gives no autonomous way to choose a new context from an
arbitrary current word, return data to lower addresses, or execute
a universal program with an unbounded-time halt detector.

Import [TransitLagRead](../../../Rule30/TransitLagRead.lean). Main theorems in
`Rule30.Transit.Lag` are `advance.follows`, `lookup.odd`, `operation`,
`dependence`, `select`, `memory`, `basis`, `receiver` and `capture`.

    make orbit_fast
    python3 -m research transit_lag
    python3 -m unittest discover -s tests -p 'test_transit_lag.py'

The native runner checks the physical register stream on ten addresses.
A separate local comparison changes the right data bit to check the
selector interpretation. The tests cover all 256 predicates of three
raw bits and every pair of lower operands for four seven-bit register
formats.
