# Register operations at a controller return

Choose a finite controller, initial state and storage width. **Exactly which tables can act on storage every time this state returns?** For Rule 30 strips with free boundary controls the answer at zero clock residue depends on just three cases. The [Lean theorem](../../../Rule30/TransitReturnExact.lean) retains the entire controller transition table on all states and realizes the chosen register operation for all initial register contents, on every return.

The same restrictions apply to a returning physical exterior with this clock residue. Supplying a periodic sequence of boundary letters by a finite Rule 30 exterior is a separate problem. In both settings the controller is closer to the boundary than the data, so the data cannot change the controller's path. This leaves the feedback needed for general unbounded memory open.

## The three cases

Number cells from the right edge, starting at zero. At tick t, the cell with index j is read at coordinate t−j. The first n cells are the controller, the next m cells are the register. One pass is one repetition of a control word. A table is **flat** if it is an attainable [unitriangular action with zero time residue](../actions/README.md). Each cell in a unitriangular action is XORed with a Boolean function of the cells with smaller indices.

Start at the prescribed controller state. Compute the first return time of each successive prefix of the controller in passes, starting with one for the empty prefix. Read a 1 whenever the period doubles, and a 0 when it stays the same. The [three-state test](../taps/README.md) starts in Clear.

| State | On 0 | On 1 | Possible m-cell register tables on return | Independent bits lost |
| --- | --- | --- | --- | --- |
| Clear | Clear | One | All flat tables | 0 |
| One | Clear | Blocked | Flat, with odd-indexed characters zero | floor(m/2) |
| Blocked | One | Impossible | Flat, with every character zero | m |

Use the **final** state to test a proposed register table. The character of its cell j is the mixed Boolean difference of its toggle with respect to inputs j−1, j−3, … down to zero or one, evaluated with remaining inputs zero. For cell zero this is just the constant toggle. The [exact bit counts](../../../Rule30/TransitFactorCost.lean) use [the flat action count](../../../Rule30/TransitExactCost.lean) as baseline.

For example, a two-cell controller counting 0 → 1 → 2 → 3 → 0 has record 11 and ends in Blocked. In an adjacent two-cell register it can leave both bits alone or flip the higher bit unconditionally on each four-pass return. It cannot change the low bit or use it to choose whether to toggle the higher bit at that return. Returning to a fixed starting state matters here. Other passes can change either bit.

## How the proof works

Fix the starting value b of the first cell. A triangular action always flips that cell or always holds it. Let A act on the rest when the first cell starts at b, and B when it starts at the other value. Instead of storing A and B directly, store A and the round trip D = B ∘ A. If the first cell holds, its return takes one pass and the rest sees A. If it flips, the return takes two passes and the rest sees D.

[Factoring a table](../../../Rule30/TransitTwoFactors.lean) gives two independent smaller tables. The first has the profile reached by reading 0, and the second the profile reached by reading 1. At a blocked node the root cannot flip, but the second factor still occurs in the code with the Blocked profile. The [inverse construction](../../../Rule30/TransitFactorInverse.lean) recovers B as D ∘ A⁻¹. [Recursing on both factors](../../../Rule30/TransitFactorCodes.lean) gives a unique code. Recursing only on the factor actually executed gives the return map. The [extension proof](../../../Rule30/TransitReturnTable.lean) replaces that factor at the chosen depth and extends its siblings by the identity on storage.

In an [uninterrupted physical orbit](../../../Rule30/TransitReturnPhysical.lean), let the exterior return at p ticks and let v be the first controller return measured in p-tick passes. At every tick p·v·k the controller is back and the register has executed the same return table k times. For any h with 2ʰ dividing p, the profile test applies when n+m ≤ 2^(h+1). The iteration statement also holds without this size condition.

## Two spacer cells separate arbitrary instructions

For free boundary controls, [one word](../../../Rule30/TransitDispatchWord.lean) implements any flat controller and a separately prescribed flat register operation for **every** old controller state. Insert two spacer cells between controller and register. Both spacers are restored at every pass for either initial value. The selected operation acts on the data produced at the preceding pass.

Two spacers are necessary in general. Ask for a three-bit controller that enables a controlled NOT between two data cells exactly when its three bits are all high. With zero or one spacer there is no word at any clock that produces the requested target on all inputs, even leaving the other outputs unspecified. This obstruction treats spacer inputs as independent bits. The following bound also permits fixed padding.

## Which raw data positions support all triangular tables?

Mark the data sites with ones, padding with zeros, starting at the right edge. In the free-control model the following conditions are [equivalent](../../../Rule30/TransitPinPrograms.lean).

- Every triangular program works at a common tick. Each may use its own fixed padding. Only the data outputs matter.
- Every triangular program works at a common positive tick, restores every padding cell whatever its value and can be iterated.
- The marked string passes the three-state test above. Its forbidden substrings are `111`, `11011`, `1101011` and, in general, `11(01)*1`.

When the test fails, the [conflicting pair](../../../Rule30/TransitPinBound.lean) consists of identity and one product toggle. For `11011` this toggle XORs the last bit with the AND of the first, second and fourth bits. The two requests give opposite answers for a mixed difference fixed by the observation time.

The [physical lower bound](../../../Rule30/TransitPinPhysical.lean) holds even with a different exterior, different padding values and different location for each program. These choices must be independent of the data. A library for d raw data bits needs at least 2d−2 sites from first to last, inclusive. The [four-bit Rule 30 library](../../compass/four/README.md) realizes all 32,768 triangular tables on `110011` at tick 512 and repeats indefinitely. [Lean verifies](../../../Rule30/TransitPinFour.lean) that six is the minimum possible span at a common tick. The argument concerns direct cell inputs and outputs in this moving frame. Other encodings and other readout speeds are outside its scope.

## Replay

    python3 -m research transit_factors
    python3 -m unittest discover -s tests -p test_transit_factors.py

[The tests](../../../tests/python/transit/test_transit_factors.py) generate all 4,096 flat four-cell actions independently using the original action enumeration. For every split into a nonempty controller and register, every controller transition table and every starting state, they compare the possible return tables from direct iteration with the profile test. They also check that the compiler preserves all transitions.
