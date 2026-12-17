# Both data cells survive to the next read

Rule 30 writes one bit of a pair and preserves the other. **The next
read gets the entire pair and the address exactly as they were left.**
This works after any number of rounds, even when all three output cells
are replaced in a diagnostic copy. The low value steers a second write
and enters an XOR that determines the next high value.

One finite example runs a round in 512 ticks. A separate theorem puts
this mechanism at unboundedly many locations in one fixed initial row.
A single pair of clock phases works at arbitrarily deep locations,
with increasing intervals between visits.

## A one-cell test

```sh
python3 -m research retained 10000
python3 -m research retained 10000 --flip X
python3 -m research retained --check
```

The five bits in order are address A, low X, high Y, target T and
auxiliary R. At tick t they occupy physical sites t down through t − 4.
The ordinary run has no edits. The comparison changes X at physical
site 337 just after the tick 338 sample.

| Tick | What to inspect | Ordinary | One change |
| ---: | --- | :---: | :---: |
| 304 | Address and data AXY before the write | 000 | 000 |
| 338 | AXY after the write, before the optional change | 010 | 010 |
| 512 | AXY at the next read | 010 | 000 |
| 606 | Change in T during the read | 1 | 0 |
| 620 | Address for the second bank | 0 | 1 |
| 752 | Which data cell the second bank flipped | Y | T |
| 850 | High value Y written for the following round | 1 | 0 |
| 1,024 | Y at that round's read | 1 | 0 |
| 1,118 | Change in T during that read | 1 | 0 |

The second bank shares a wire with the first. Its two candidate data
values at tick 620 need not agree between the runs. The intervention
changes both the choice of destination and the later high write.

The initial patch at −4 through 24 is `RTYXA` followed by
`000001011001100101001101`, with zero on both sides. For any five
initial bits, the following operations repeat every 512 ticks.

1. From 0 to 94, XOR the selected value into T, complement the selected
   bit and invert A. The post-read low bit is U = X XOR (NOT A),
   with X and A taken from tick 0.
2. At 108 the low wire holds U. By 240 the second bank flips Y if U
   was 0 or T if U was 1, and XORs the selected input into R.
3. At 304 the address and data are (NOT A, X, Y XOR U), using A, X and
   Y from tick 0. From 304 to 338 flip only the addressed data bit.
4. At 512 the complete triple still equals the tick 338 output. T and
   R may have changed in that interval. Another read starts immediately.

The net update is `(A,X,Y) → (NOT A, X XOR A, Y XOR X)`.
[RetainDemo](../../../Rule30/RetainDemo.lean) checks the full operation and
control-word return in parallel on all 32 inputs. Its theorems
`Ready.gap` and `Ready.test` check replacement and the one-cell comparison.
The [browser helper](../../../docs/retained.mjs) simulates each individual tick.

## One row with unboundedly many locations

Use the unmodified second seed in [the rotating loop](../rotating_loop/README.md).
Negative sites repeat the period `1111001101000101111` and nonnegative
sites are zero. In coordinates j = site − tick, take j to be the
rightmost changed cell after P = 2^i ticks. Use it as A with X, Y,
T and R on j − 1 through j − 4. For all sufficiently large i, the same
register operates at every visit on a fixed schedule with spacing P.

| Event | Tick relative to the early read |
| --- | ---: |
| Read X or Y into T by XOR and flip the addressed bit | 0 to 80 |
| Use the resulting low bit to select Y or T and read it into R | 6,435 to 6,515 |
| Flip one of X and Y with the opposite address to the early read | After the second bank, for 20 or 26 ticks |
| Read this address and both data bits again, all unchanged since the write | P |

If an earlier write addressed X, the following high write is
`Y XOR X XOR c`, using both **stored** data and one fixed polarity bit c.
Both the new high value and its effect on T change when that X alone is
flipped in a comparison. The same edit switches the second bank's
destination. This holds however many rounds preceded the edit.

### Why a long gap preserves the whole register

Every cell in the moving frame updates by XOR with a function of the
cells strictly to its right. During P ticks the entire region to the
right of j returns, and j flips. Thus the return has the form

```text
A ↦ NOT A
X ↦ X XOR f(A)
Y ↦ Y XOR g(A,X)
```

Only 64 choices of f and g are possible. The choice depends solely on
the right exterior. For each choice, a kernel-checked 19-cell clock
trajectory supplies one early read phase and one later write phase.
For all eight initial triples, the write produces precisely the
triple of the next read. A change of the three output cells can be
realized by a change of just those three initial cells, by solving from
right to left. The gap therefore acts as the identity on **every**
possible triple. No assumption that the cells stay constant between
samples is needed.

The phases are fixed for every visit, independent of the input data.
Only finitely many combinations of phases occur. The proof gives a
single common pair of phases used at unboundedly many locations.
It does not identify which pair occurs infinitely often. A chosen
location can be initialized to any triple by changing three sites at
tick zero. The proof gives no common initialization of arbitrary data
at all locations or an unrestricted transfer between them. The main
address still alternates. These results do not establish a growing
programmable tape or a halt detector.

| Lean file | Main result |
| --- | --- |
| [RetainRegister](../../../Rule30/RetainRegister.lean) | Exterior determines one of 64 return maps |
| [RetainClock](../../../Rule30/RetainClock.lean) | Alignment and the early read |
| [RetainSweep](../../../Rule30/RetainSweep.lean) | Packed eight-input orbit agrees with Rule 30 |
| [RetainMatch](../../../Rule30/RetainMatch.lean) | A fixed clock for every return map |
| [RetainGap](../../../Rule30/RetainGap.lean) | Arbitrary output replacements survive to the next input |
| [RetainForever](../../../Rule30/RetainForever.lean) | Every visit, all sufficiently deep locations, shared timings |
| [RetainFeedback](../../../Rule30/RetainFeedback.lean) | A low write affects the next high write and read |
| [RetainBranch](../../../Rule30/RetainBranch.lean) | The same stored bit steers an overlapping bank |
