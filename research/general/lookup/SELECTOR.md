# A truth table of any finite size with one cell per entry

A Rule 30 row stores a binary address and the contents of every entry
in a table. Set those cells before launch. With no further intervention,
one cell gives the selected entry at a tick determined by the address
width. Each table entry occupies **one** cell. Each address bit has
one copy per entry. The only other initial cells are constants.

For example, the table `0110` gives the XOR of a two-bit address.
Address `01` selects its second entry, so the answer is 1.

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lookup.selector 0110 01
python3 -m research.general.lookup.selector 0110100110010110 1101
python3 -m research.general.lookup.selector 01 1 --stationary
python3 -m unittest tests.python.general.test_selector
```

The [replay](selector.py) uses the vectorized runner when available.
For the first two examples, watch site −2,867 at tick 5,893 and site
−17,363 at tick 35,989, respectively. Both are high. The third command
uses an all-time alarm. The replay checks its scheduled tick, 177,999.
Lean proves the absence of other hits, including all startup ticks.

[A conditional result](SINGLE_COPY.md) gives a sufficient test for
removing all input copies. It asks for a single reversible toggle at
every finite width. The unbounded test remains open.

## What one test does

Number rays by `n = t − x`, with `x` the physical site. A marker at
a boundary carries a Boolean value c. The number of complete 12-tick
pulses before the marker is a separate, unbounded delay. Two blocks
update the Boolean value while adding a fixed delay.

| Block | Input cell | Updated value | Rays | Pulses added |
|---|---|---|---:|---:|
| N | x | (NOT c) AND x | 178 | 10 |
| O | x | c OR x | 232 | 13 |

Run N, O, N in order. The first N reads a constant 1. To check x
against 1, give O a constant 0 and the final N the bit x. To check
against 0, give O the bit x and the last N a constant 1. Either way
the answer is **old c AND (x equals the requested value)**. The
input itself always appears unmodified. A test takes 588 rays and
33 pulses. Its input ray is 427 past the start for a positive test
and 215 for a negative test.

## The full lookup

Each entry has a product of k+1 tests. First test the entry against
1. Then compare the k address bits against a fixed binary string,
most significant bit first. The fixed strings count from zero to
2^k−1. Every comparison uses the carry produced by the preceding one.

After a product the [delay instruction](../../bobbin/relay/TWENTY_THREE_WRITE.md)
adds nine pulses on failure and eight on success. O with input 1
resets the carry to true for the next entry. The delay continues to
accumulate. Exactly one address matches, so the marker arrives one
pulse early if and only if the selected entry is high. A raw cell
distinguishes the two cases nine ticks into the final comparison.

For k address bits define N = 2^k, W = 588k+972 and T = (396k+660)N+85.
The finite patch occupies sites −(168+WN) through 0 on a zero
background. The answer is at site T−168−WN at tick T. Entry j is at
site −(168+Wj+427). The following k tests hold the repeated address.
Changing an entry after choosing the template changes only its site.

| Address bits | Entries | Patch length | Ticks |
|---:|---:|---:|---:|
| 0 | 1 | 1,141 | 745 |
| 1 | 2 | 3,289 | 2,197 |
| 2 | 4 | 8,761 | 5,893 |
| 4 | 16 | 53,353 | 35,989 |

## How close is the lookup to the minimum time?

Let k be positive and vary **both** the address and the table.
Allow each initial cell to use any function of a single fixed input
bit. Constants, negations and arbitrary repetition are all allowed.
For any output at a fixed site and tick t that gives the selected
entry on every input, Lean proves

    2t ≥ 2^k + k.

The output sees 2t+1 cells in its initial light cone. Every one of
the 2^k+k inputs must be represented. The extra cell on the far
left cannot serve as the sole representative of any input. A
change there always flips the output if the rest of the cone is
unchanged. Every lookup input, by contrast, can change the answer
on one assignment and be irrelevant on another. For a data bit,
compare looking at its own address with looking elsewhere. For an
address bit, compare a table that copies it with a constant table.

The construction above therefore comes within a factor O(k) of
the best possible lookup time under this input convention. This
argument gives no such lower bound for an individual Boolean
function with a hardwired table.

## What counts as one orbit

For any k, place **all** 2^(2^k) truth tables in order, one per
interval of length 2T+1. Supply each interval with copies of the same
k variables. On row T, the center cells of these intervals realize
every k-variable Boolean function. The backward light cones fit
inside their respective intervals. The same construction works on a
ring whose circumference is the total length of the intervals.

In the terminology of [Castronuovo, Dennunzio and Margara, definitions
2.10–2.13](https://arxiv.org/abs/2610.34096), this proves unrestricted
k-universality on the line and ring in every arity. Every valuation
gives one ordinary evolution. On a given evolution only the output
site changes when selecting another function. The variable copies
make this an unrestricted seed. Completeness with **each address
variable occurring just once**, including their specific seed
`1 x₁ … xₖ 1`, remains open in general.

The [stationary variant](../../../Rule30/SelectorAlarm.lean) instead
routes the result of one lookup to the same 193-cell detector at sites
−194 through −2. Its west exterior is a checkerboard and its east
exterior is zero. A match occurs exactly once for a high entry and
never for a low one. The fixed detection word is independent of k.
Both variants have predetermined computation times. Turing
universality would require running unbounded computations on one
fixed input without supplying a time limit.

## Proofs in Lean

| Question | Result |
|---|---|
| Are both physical gates exact at arbitrary incoming delays? | [run_fast and run_slow](../../../Rule30/SelectorRun.lean) |
| Does a product of any length work? | [multiply](../../../Rule30/SelectorLiteral.lean) and [count](../../../Rule30/SelectorSum.lean) |
| Does the table select the correct entry? | [truth](../../../Rule30/SelectorTable.lean) and [physical](../../../Rule30/SelectorQuery.lean) |
| Do the initial cells meet the input restriction? | [draw](../../../Rule30/SelectorSites.lean), [data_iff](../../../Rule30/SelectorPins.lean), [physical_edit and literal](../../../Rule30/SelectorProjection.lean) |
| How fast can any raw-cell lookup be? | [sensitive and interior](../../../Rule30/SelectorLower.lean), [ticks](../../../Rule30/SelectorCost.lean) and [bounds](../../../Rule30/SelectorBounds.lean) |
| Can all functions appear simultaneously? | [synchronous](../../../Rule30/SelectorAtlas.lean) and [circle and resources](../../../Rule30/SelectorCycle.lean) |
| Can the selected bit drive more work? | [contact](../../../Rule30/SelectorContact.lean) and [fired, exterior and single](../../../Rule30/SelectorAlarm.lean) |
