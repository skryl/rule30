# Literal heads throughout the compiled Mirror run

The [Forte](../forte/README.md) installation originally exposed the raw
head bit up to a chosen phase-five write. The same Rule 30 row now has
an interpretation starting at tick zero that exposes the literal head
on **every** command. Each terminal high still contains multiple
[Bellows](../bellows/README.md) reports at two fixed adjacent cells.

For all initial counter values X and Y, the following are equivalent.

* The interpreted Mirror program halts.
* Three physical high heads occur ten commands apart on the rooted
  moving execution.
* From any starting time, the stationary comparison of columns −1
  and 0 thirteen ticks apart eventually reports a difference.

On a positive input, the moving highs eventually repeat at offsets
0, 10, 20 and 34 of each forty-command cycle. The four command
intervals contain at least 11, 8, 12 and 7 disjoint complete stationary
reports respectively. The whole cycle contains at least 40.
[The two main theorems](../../../Rule30/CopperRefrainResult.lean) are
`matching` and `repeated`.

## How the physical heads stay literal

Let E be the initial binary queue age, P the number of physical ticks
per strobe and j the command index. The uncorrected launch strobe is

```text
n = 2^j · (2 body(tape) + 5) − E.
```

The tap of rank j+1 changes polarity every 2^(j+1) strobes. Inspect
its reference value at strobe (2^j − E) modulo 2^(j+2).
A high reference means the uncorrected tap already gives the head.
A low reference means it gives the complement. Each reference can
be computed from the installed clock independent of the current
tape. No search for a successful halt signature is involved.

| Reference history through j | Correction added to n |
|---|---:|
| All high | 0 |
| Low now | 2 · 2^j |
| High now, low earlier | 4 · 2^j |

[The corrections](../../../Rule30/CopperRefrainAnchor.lean) are nondecreasing.
They never alter the lowest set bit of the absolute age.
[The finite band comparison](../../../Rule30/CopperRefrainParse.lean) recovers
the unique rank and tape. The [next duration](../../../Rule30/CopperRefrainMove.lean)
is the original pop plus append cost using the literal physical bit,
plus the increment of the correction. An isolated diagnostic inversion
at that tap excludes every parse keeping the old head at this rank.

All calibrated commands retain their original launch dates.
[The installed execution](../../../Rule30/CopperRefrainMirror.lean) begins at
tick zero, keeps the original sender contact and fits the first complete
report inside the same [phase-four write](../../../Rule30/CopperRefrainContact.lean).
The [rooted visits](../../../Rule30/CopperRefrainVisit.lean) use only these moving
rows and the clock. The [report bounds](../../../Rule30/CopperRefrainReturns.lean)
allow for the later shifts of the command boundaries.

## Limits and verification

The moving relation is a mathematical interpretation. Computing its
reference cells, following taps and parsing bands can require unbounded
work. Only the stationary listener has fixed observation cost. It checks
every tick and receives a continuing consequence of the first compiled
seek decision. The later triples are genuine moving reads on the same
orbit. An independently triggered report from each such triple, for an
arbitrary interpreted program, remains open.

```sh
lake build Rule30.CopperRefrainResult
python3 -m unittest discover -s tests -p test_copper_refrain.py -v
python3 -m research copper_refrain
```

The small [numerical example](copper_refrain.py) uses two rules and four
regenerations. Ordinary native evolution checks the moving taps and
strips from tick zero. The [tests](../../../tests/python/copper/test_copper_refrain.py) also
cover all 1,024 polarity sequences of length ten. The infinite and
compiled claims come from Lean.
