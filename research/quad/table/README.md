# Repeating selection from pairs of physical cells

A moving selector chooses between two literal cells, writes the selected
bit, and uses that write to choose between two more cells. The circuit
restores its control interface and continues on the same Rule 30 orbit.
There is a proof for every visit, including arbitrarily late ones.

Any finite list of pairs can precede the repeating part. An optional
[chain of remote writes and timing tests](../rhythm/README.md) can compute
the first selector. All these initial rows have a common periodic left
background and a blank right background.

**Limit.** The list is prepared in advance. The infinite continuation
reads fresh copies of the pair `10`, so its selector alternates. There is
one bit of control passed between visits. This does not provide a way to
return to an arbitrary earlier pair or a universal simulation.

## An unedited visit

Use ray coordinates. At tick `t`, ray `k` is physical site `k+t`.
Write `j` for the beginning of the control marker at a visit. The marker
has a literal selector `q` at offset five. Its other cells depend on
`q` too. Define `pick(a,b,q)` to be `a` when `q=0` and `b` when `q=1`.

| Elapsed ticks | Rays | Observation |
|---:|---|---|
| 0 | `j+5`, `j−65`, `j−18` | Selector `q` and choices `a,b` |
| 0 | `j−2748` | Initial value 1 |
| 2114 | `j−2748` | Written value `w = pick(a,b,q)` |
| 4228 | `j−5501` | Restored selector `w` |
| 4228 | `j−5571`, `j−5524` | Next choices `c,d` |
| 6342 | `j−8254` | Next write `pick(c,d,w)` |

The next visit starts at ray `j−5506` after 4,228 ticks, 1,278 physical
sites to the left. The same law holds for an arbitrary remaining program.
In the repeating part, `a=c=1` and `b=d=0`. A 1 becomes 0 on the write
ray every other visit.

## Which cells matter?

For the direct encoding, keep the selector and all later pairs fixed.
All four settings of the first pair can be realized by varying only
rays −65 and −18 of the initial row. The two cells are genuinely
independent inputs. The incoming selector can also be computed remotely.
In the encoding with a remote prefix, changing its initial command
changes only one site.

Separate intervention theorems test the dependencies inside the run.

* At any visit, replacing only the two choice cells changes the lookup
  to the new pair and leaves every later instruction ready.
* Replacing **only** the written bit at tick 2,114 changes the next
  selector to the replacement value. The circuit repairs the rest of
  the marker around this value. The next two choices and the program
  below them are unaffected.
* These tests also work at arbitrarily late visits on the repeating
  background, including a combined test of both choices and the
  preceding write.

The unedited execution requires none of these changes.

## Preparation and proof

Each visit uses two 2,753-ray blocks. During the 2,114 ticks of each
crossing, the lower edge presents the same two-bit temporal trace for
all choices and all allowed selectors. This trace has period 46.
The next block therefore evolves independently of the decision until
the new control arrives. The proof allows *any* continuation above
the bounded incoming marker.

A finite program is compiled from its end. At each block the encoder
reverses the lower row under the common edge trace. It can do this by a
descending scan because the left argument of Rule 30 is XORed with
the OR of the other two. The encoder never evaluates the lookup results.
At any boundary the remaining lower row is exactly the compiled suffix.

For the infinite continuation the blocks already fit together. A
waiting block advances two phases relative to its upper neighbor.
The crossing takes `2114 ≡ −2 mod 46` ticks, bringing the next block to
phase zero. The two block types alternate, giving a spatial period
of 126,638 rays. A checked 25-cell inverse synchronization property
proves that every finite compiler output agrees with this same
background sufficiently far left.

For the long crossings, Lean checks ordinary light cones together with
a correlated set of possible right continuations. A compact schedule
specifies how many additional bits to retain at each step. Lean
reconstructs candidate sets backwards and checks their coverage,
the retained bits and the two lower edge bits. A separate induction
extends the finite crossing laws to arbitrary programs and infinite time.

The top-level module is [GliderTableRun](../../../Rule30/Quad/GliderTableRun.lean),
in namespace `Rule30.Quad.Glider.Table`.

| Statement | Lean results |
|---|---|
| Finite certificates and all continuations | `checked`, `verified`, `cross`, `carryOn` |
| Exact program suffix and second selection | `Machine.step`, `Machine.append`, `Machine.twice` |
| Physical independence and intervention tests | `independent`, `Machine.load`, `Machine.redirect`, `Loop.probe` |
| Infinite execution from a finite patch | `left_period`, `tails`, `release`, `Loop.recurring` |
| Remote commands entering the same loop | `connect`, `Mixed.independent`, `Mixed.tails`, `Mixed.release` |

## Replay

```sh
python3 -m research quad_table --check
python3 -m research quad_table 01 10 --pre '400=1 z000' --copies 5
python3 -m research quad_table 10 01 --flip 0 write
python3 -m unittest discover -s tests -p 'test_quad_table.py'
```

The first command checks all eight inputs and 24 separate single-cell
interventions. The second includes a remote write, a word test, two
programmed lookups and five additional visits. The last two commands
include diagnostic edits. The native orbit runner receives the complete
initial row and samples the actual physical sites.
