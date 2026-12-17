# Choose the first twelve scanner outputs

Pick any binary string up to twelve bits long. Change at most the
eighteen sites from 202 to 219 of a single starting row. Read site
296 at tick 953 and every 2,634 ticks thereafter. The readings spell
the requested string, earliest bit first.

[Try a sequence](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927)
by clicking any bit in the Target row. The simulator looks up an
initial word, forms the initial row and runs Rule 30. The Read and
Count rows come from cells of that run.

| Requested bits | Input word | Observation |
| --- | ---: | --- |
| [010101010101](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927) | 1,859 | The counter alternates between zero and one at the load times. |
| [010100110100](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=010100110100&t=29927) | 2,207 | The first byte is ASCII S. |
| [000000000001](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000001&t=29927) | 19,449 | The first report occurs at tick 29,927. |
| [000000000000](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000000&t=31608) | 68,012 | No report occurs before tick 31,608. |

The [stationary scanner](../../compass/scanner/README.md) loads a counter from each
answer. It restores the count to one before the next pass while the
word on the right continues evolving. A fixed 2,649-cell detector
reports exactly the answers equal to one, even if watched continuously.
The left background is fixed and ultimately periodic. The far right
is blank. The interactive view uses a finite window containing the
whole dependency cone for the selected number of passes.

## Search and independent replay

```sh
make scanner_search orbit_fast
python3 -m research scanner_search --show 010100110100
python3 -m research scanner_search --verify
python3 -m research scanner_search
```

The [C++ search](../../../native/scanner_search.cpp) scans integers in increasing
order. The state is the entire right-hand word with low bits first.
Each pass prepends the same 2,634 bits of the stationary controller.
A packed update computes 64, 256 or 512 sites at once, depending on
the available CPU. The AVX-512 path uses double shifts when VBMI2 is
available. Use `--backend scalar` to check the portable path.

Read one output at a time. The search stops a candidate early only
when all extensions of its observed prefix have already appeared
for smaller inputs. To see why this is safe, arrange the possible
answers in a binary tree. A leaf becomes complete when the first
candidate reaches it. A parent becomes complete when **both** children
are complete. Skipping a complete subtree preserves every minimum.

A search through input 246,294 inclusive filled all 4,096 leaves.
The [table](../../../docs/scanner-inputs.mjs) is indexed by the output, most
significant bit first. For a shorter prefix take the smallest witness
over the corresponding interval. Use `--write` to rebuild the table
and the fixed left window. This runs the independent replay first.

The [replay](scanner_search.py) starts from a finite cut of the full
initial row and uses the [independent orbit runner](../../../native/orbit_fast.cpp).
It checks 49,152 output bits. On every pass it also measures three
operands at tick 950, the zero test at 1,791 and the return signal at
1,796. No intermediate state is loaded from the search.

## What Lean checks

The complete check passed on Lean 4.19.0. It assembled all 256 groups
of 16 witnesses and checked the final theorem `twelve`. Its axiom
report contains only `propext`, `Classical.choice` and `Quot.sound`.
This establishes the entire twelve-bit table including continuous
detector behavior over the first twelve passes. The standard build
checks the general proof and two examples. Reproduce the complete
table proof with the separate command below.

[CompassPrefixes](../../../Rule30/CompassPrefixes.lean) proves that the packed
evaluator gives exactly the physical readings. The theorem `programmed`
also accounts for the detector at every tick in all twelve passes.
[CompassExamples](../../../Rule30/CompassExamples.lean) proves the two timing
claims in the last two rows of the table in the normal build.

The separate [certificate generator](../../../scripts/verify_scanner.py)
emits a Lean theorem for each witness. Each is checked with
`decide +kernel`. Interval proofs assemble the witnesses into `twelve`,
quantified over all targets below 4,096. The only inputs from the
search are the proposed witness integers. The theorem requires each
one to fit in eighteen bits and checks every measured bit. The
minimality of the witnesses is a property of the search algorithm
outside this proof.

```sh
lake build Rule30.CompassExamples
lake env python3 scripts/verify_scanner.py --sample
# Full run, computationally intensive
lake env python3 scripts/verify_scanner.py
```

The full run writes Lean sources and compiled modules to
`.lake/ScannerProof/` and prints the axioms of `twelve`.
The two checks answer different questions. The replay checks the
implementation and the starting rows used by the simulator. Lean
connects the evaluator to the infinite mathematical orbit.

## Limit

The scanner can return indefinitely. The table specifies only the
first twelve visits. Increasing a search limit would establish another
finite bound. An unbounded construction would need a proof that works
for every input length, and universality would also require simulation
of a known universal machine.
