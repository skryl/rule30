# Two direct Rule 110 updates with three earlier causal contacts

A 15-cell station consumes a raw input stream. For every sliding window
of five inputs, **all three first-update cells precede the second-update
cell** on one autonomous Rule 30 orbit. The values are direct physical
bits. No inversion, running decoder or precomputed update data is needed.

On input `00010`, the three earlier cells read `011`. The later answer
is one. In three separate diagnostic reruns, changing just one of the
three earlier cells changes the later answer to zero. The other two
earlier samples remain unchanged. The Lean proof covers every initial
exterior and every occurrence of this input window.

This is a bounded two-layer transducer. It has a code for recent input
history. The causal test does not establish a stand-alone Rule 110 gate
on three freely substitutable inputs, or a path to arbitrary depth.

## The smallest causal example

```sh
python -m research forward_loom_braid_cascade 00010
python -m research forward_loom_braid_cascade 00010 --assign 111
python -m unittest discover -s tests -p 'test_forward_loom_braid_cascade.py'
```

| Event | Tick | Site | Ordinary bit |
| --- | ---: | ---: | ---: |
| First result for 000 | 35 | −19 | 0 |
| First result for 001 | 48 | −29 | 1 |
| First result for 010 | 61 | −39 | 1 |
| Second result for 00010 | 65 | −35 | 1 |

Each intervention occurs just after sampling the cell. The `contact`
replay checks the three pre-edit values and the resulting fourth cell.

| Assigned triple | Cell at tick 65 | Station restored |
| --- | ---: | --- |
| 011, ordinary orbit | 1 | yes |
| 111, only first changed | 0 | yes |
| 001, only middle changed | 0 | yes |
| 010, only last changed | 0 | no |

Across all eight assignments U, V, W the fourth cell computes
`(U OR NOT V) XOR W`. For example, forcing `000` yields one even
though the Rule 110 table gives zero on `000`. This distinguishes
causal participation from an unrestricted Rule 110 interface.

Keeping the final high gives a two-input gate `(NOT U) AND V`.
Both earlier sites can be assigned independently. The moving station
and western controls then return to their ordinary state, so the two
updates continue correctly on every subsequent round. Other eastern
cells may still differ. The interventions test causality. They are
absent in the ordinary run.

## Arbitrary length

```python
from research.forward_loom_braid.cascade.forward_loom_braid_cascade import board, replay, contact
bits = "00010110101001101"
seed = board(bits)
trace = replay(bits)
print(trace.first, trace.second)
print(contact(bits, "111"))
```

For N raw input bits the output strings have N−2 and N−4 samples when
N ≥ 5. The sample for the first update at index i is at tick 13i+35,
site −10i−19. For the second update it is at tick 13i+65, site −10i−35.
Both are lines in spacetime. They do not form simultaneous rows.

1. Set sites 0 through 14 to the little-endian bits of
   `16529 XOR input[0]`.
2. Start y at zero. Process each remaining input s followed by one zero.
   At each step use `y = _evolve((y << 23) | (7673154 ^ s), 13)`.
3. Install `preload(word(y, 23*N), 13*N, (0,), "auto")` at sites −23N
   through −1. Both exteriors are free.

At tick 13k the station begins at J = −10k. Its low pin holds the
inverse of input k. Its other 14 cells encode a class of the five
preceding raw inputs, padded with initial zeros. There are ten
codewords. The next command sits at J−23 through J−1. Site J+1 at
tick 13k+9 gives the newest first result. Site J+5 at tick 13k+13
gives the newest second result. The next station is then ready ten
cells west.

## Proof map

The Lean files `Rule30/ForwardLoomBraidCascade*.lean` use namespace
`Rule30.ForwardLoom.Braid.Cascade`.

- `Gate` and `Turn` prove the finite cones for both outputs and
  the command guard for all continuations.
- `Series`, `Rows` and `Period` establish both stream coordinates,
  equality to `step110 (step110 v)` on any finite interval, and
  eventual periodicity of the western tail for eventually periodic
  inputs. Its period may depend on the input.
- `Assign`, `Contact` and `Route` follow three diagnostic assignments
  on the actual orbit. `differs` records the counterexample for an
  unrestricted Rule 110 substitution.
- `Resume` proves indefinite correct continuation after changing
  either or both of the first two samples while keeping the third high.
- `Finite` proves the intervention table for an embedded finite patch.
  `finiteWitness` proves the three separate single-site causal effects.

The remaining problem is a reusable layer interface that transports
previously generated values at arbitrary depth. The present finite
register and two readout lines do not supply that interface or an
intrinsic universal halt signal.
