# Sixty-four ticks per recurring operation

**All 4,096 flat four-cell tables can be repeated indefinitely on four consecutive moving cells, with the physical program restored on every pass.** One pass lasts 64 Rule 30 ticks. [Lean proves](../../../Rule30/TransitReturnMinimum.lean) that at least one of these tables needs all 64 ticks. Even allowing a separate duration and an arbitrarily long finite exterior for each table cannot reduce this worst case.

A flat table is an attainable [zero-residue action](../actions/README.md). Its 12 independent bits give 4,096 programs. The [six-site library](../../compass/four/README.md) uses two spacers to reach the larger set of all 32,768 triangular tables on four data sites.

## Running a controller and a register

Split the four consecutive cells into a controller and a register. [The three-state test](../factors/README.md) determines exactly which operations can run on the register whenever a specified controller state returns. [Theorem `Library.physical_iff`](../../../Rule30/TransitReturn64.lean) proves this directly for a recurring 64-tick physical program when the total width is at most four. The controller follows the entire requested transition table on every pass. Once the starting state is chosen, the program works with arbitrary initial storage and computes on the modified data at the next return.

Here is a two-state controller with a three-cell register. Number the data cells outward from the boundary. Write d for the controller and v, w, u for the remaining bits, ordered from least to most significant.

    from research.transit.study_return.transit_return import compile_return

    controller = (1, 0)
    register = (1, 4, 7, 2, 5, 0, 3, 6)
    key, exterior = compile_return(controller, 0, register)
    print(hex(key), hex(exterior))  # 0xa05 0x4e50e

Put d, v, w, u at sites 0, −1, −2, −3 respectively, with d initially zero. Put bit j of the exterior at site 1+j. The 19 exterior bits in increasing site order are `0111000010100111001`. Fill everything else with zeros. Read the same sites shifted right by one site per tick. The first 64-tick pass flips d to one. The next returns d to zero and updates storage as follows, using the old values on the right.

    v' = v XOR 1
    w' = w
    u' = u XOR (v XOR w)

Starting at register zero, the register values at successive controller returns are 0, 1, 4, 5, 0, … . Each new value affects the next operation. Data flow is still triangular. The register cannot alter the controller’s path. This finite family gives no general access to unbounded storage.

## Upper bound

The [search](transit_return.py) grows finite programs from the blank exterior. Its state over one period records two binary signals at each tick. Signal A is the cell next to the data and B is the OR of the first two exterior cells. A new cell on the data side follows X(t+1) = X(t) XOR B(t). Its two boundary signals are X and X OR A. When the XOR of B over the period is one, the period doubles, and the two initial cell values differ by a shift of half the new period.

The search groups cyclic shifts of the same signals, tries all starting phases and records a program for each table. Every selected program fits in sites 1 through 73. These programs are [stored as bit planes](../../../Rule30/TransitReturnPlanes.lean), with one lane per table. The [kernel check](../../../Rule30/TransitReturnCheck.lean) verifies all 16 input states on all lanes, including restoration of the complete exterior. The [physical proof](../../../Rule30/TransitReturnLibrary.lean) converts each lane into an actual finite initial row and verifies agreement with its 12-bit program. The proof of iteration uses exact exterior return.

## Lower bound for arbitrary program length

For each duration from 0 through 63, begin with the all-zero signal pair. Prepend either initial bit. Keep the edge only if that bit comes back after the specified duration. A whole finite exterior return implies a return of each suffix to its right. Induction over these suffixes puts every possible pair of signals in a finite closed set.

The [catalog](../../../Rule30/TransitReturnCatalog.lean) has 2,623 entries over all 64 durations together. Lean [checks the roots and every required edge](../../../Rule30/TransitReturnClosure.lean) and [proves coverage](../../../Rule30/TransitReturnCover.lean) for arbitrary finite exteriors. Matching signals imply identical strip actions. Thus these durations together can realize at most 2,623 actions, fewer than the 4,096 different flat four-cell tables. The argument requires the exterior to return in full. It does not bound isolated observations on a changing exterior.

For **any** positive return time p, [theorem `ReturnTrace.compress`](../../../Rule30/TransitReturnLength.lean) gives a finite bound on the search. A returning exterior has a replacement of length at most 3^p−1 that acts identically at every tick on every strip width. Any n prescribed leading cells can be retained at an additional cost of n cells. There are only three possible effective drive letters per tick. Whenever two suffixes have the same p-letter trace, deleting the intervening segment preserves the return and the entire observable drive.

## Verification

    make orbit_fast
    python3 -m research transit_return
    python3 -m research transit_return_bound
    python3 -m unittest discover -s tests -p test_transit_return.py

The [native replay](../../../native/orbit_fast.cpp) checks all 65,536 program and initial data combinations. Each is given its own complete light cone with 128 zero cells to the right of the program area. The [tests](../../../tests/python/transit/test_transit_return.py) also check the example over 16 passes from every initial register value. The generation scripts compare against the saved Lean constants by default. Add `--write` to regenerate them.
