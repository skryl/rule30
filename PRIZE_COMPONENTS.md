# Problem 1 · Restrictions on an alternating column

How many ways can a column alternate if both sides of the initial row are
free? The finite graphs below give an upper bound on the number of possible
left sides. Among the nearest `m` initial sites on the left, at most

    2^((log₂(109/100)/2 + o(1)) m)

different words can support alternation from low through tick `m`. The
exponent per site is below 1/16. This bound allows any right side. With
a leftmost black cell there are also only three remaining cases for the
distances between responses. All calculations in this note are Python
checks outside Lean. The single-seed period-two question remains open.

## Reproduce

Use the optional numerical dependencies only for this experiment.

```sh
python3 -m pip install -r requirements-components.txt
python3 -m unittest discover -s tests -p test_prize_components.py -v
python3 prize_components.py --width 30 --mode all --growth 13 18
python3 prize_components.py --width 40 --mode double --returns
```

## What the graph covers

Choose the low phase of the alternating column as time zero. Sample the
cell immediately to its right every two ticks, starting at zero. Call
this binary sequence `q`. A gap of `d` means two successive high samples
are `d` pairs apart. Thus `22` means two consecutive gaps of two pairs.

At width `w` a vertex stores the next `w` cells to the right, nearest in
bit zero. Update by Rule 30 twice. The left inputs are 0 then 1, and
the two right inputs range over all four bit pairs. Every genuine
trajectory follows edges in this graph. Fresh exterior choices at each
tick may allow paths that no single initial row can realize. Independently
checking all 16 vertices at width 4 rules out adjacent high samples and
five consecutive lows on any path. Hence all complete gaps lie in 2..5,
including on finite paths.

Deleting the farthest bit projects each edge to an edge at the previous
width. The two discarded cell values during the pair serve as exterior
inputs. A strongly connected component containing a cycle therefore
projects inside one cyclic component. We retain all such components,
including single vertices with self-loops, extend each word by either
bit and recompute the components. This finds every recurrent case at the
next width. It does not assume the initial vertex lies on a cycle.

`--mode all` performs this search without further filters. The optional
`mixed` mode asks for at least two distinct gap lengths in the component.
`double` also requires the word `22` somewhere in it. Both conditions are
preserved by projection, since the observed bit is unchanged. A path
using `22` arbitrarily late with a nonperiodic response eventually lies
in a component satisfying both conditions at every fixed width.

## Width 30

There are 15 cyclic components with 847,463 vertices in total. Eleven
have just one gap length. The other four have the following maximum
consecutive runs of each gap. A star means arbitrarily long runs are
possible in the graph. The last three columns give the counting check
below.

| Vertices | 2 | 3 | 4 | 5 | Window length L | Windows | Power k |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 587,756 | 0 | 1 | 0 | * | 13 | 253 | 157 |
| 203,375 | 1 | 4 | 0 | 4 | 13 | 98 | 4 |
| 32,780 | 26 | 1 | 1 | 2 | 18 | 274 | 700 |
| 191 | 0 | 3 | 0 | 2 | 13 | 5 | 1 |

To measure a run of gap `d`, start with all high vertices. Repeatedly
take all endpoints reachable after `d-1` lows and one high. The sets
decrease by monotonicity. The last nonempty set gives the maximum. A
nonempty fixed point gives the star.

For a second test assign each vertex a distance from one fixed vertex.
Take the gcd `g` of `distance(u) + 1 - distance(v)` over all edges
`u → v`. It is positive because the differences sum to the length of
each cycle. Every step increments the distance modulo `g`. When each
residue has a unique output bit, `g` is a period of every response in
the component. The 191-vertex component forces period 19. The eleven
single-gap components also force periods.

## Consequences with a left edge

In [CenterAlternating.lean](Rule30/CenterAlternating.lean),
`Alt.phase` aligns a hypothetical period-two tail to a low tick and
`Alt.Phase.aperiodic` rules out every eventual period for `q` when
there is a leftmost black cell. A path in a finite graph eventually
stays in a single cyclic component. This leaves the first three rows.

* In the first row, only 3 and 5 occur, with no adjacent threes.
* In the second, only 2, 3 and 5 occur. Twos are isolated, with at most
  four consecutive threes or fives.
* In the third, every one of the 111 windows of 13 gaps contains `22`.
  So `22` recurs arbitrarily late. At width 40 the `double` search
  leaves a single 336,620-vertex component. Its maximum runs are
  `(22, 0, 1, 1)`. Between successive fives the possible strings are
  `2` and `2^m 4`, where the exponent counts repeated twos and
  `m ∈ {3, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22}`.
  After a singleton `2`, the next intervening string must be `2224`.
  The program checks the exclusions of `42` and `54` before enumerating
  these strings. Fives recur by `Alt.Phase.fives`.

In particular, sufficiently late runs of twos, threes and fours have
length at most 22, 4 and 1 respectively. No numerical starting time is
asserted. The first row still permits long runs of fives. See
[PrizeFive.lean](Rule30/PrizeFive.lean) for a separate Lean bound.

## Counting all responses, with or without an edge

Within each cyclic component enumerate all gap windows of length `L`.
Each window gives an edge from its first `L-1` gaps to its last `L-1`,
appending gap `d` at weight `(100/109)^d`. Every actual train follows
this overlap graph. Overlaps may introduce extra trains.

Start with value 1 at every vertex. At each step replace each value by
the sum over its outgoing edges of
`100^d · 109^(5-d)` times the previous value at the destination.
After `k` steps, dividing by `109^(5k)` gives the total weight of all
`k`-step continuations. The integer test is that every numerator is
at most that denominator. At the powers in the table this holds. The
32,780-vertex case uses the longer window after the first test is
inconclusive. Each single-gap component has one window and passes at
`k = 1`.

By grouping paths into blocks of `k` steps, the weight sum remains at
most 1 for every multiple of `k`. In an `n`-sample word the complete
gaps have total length at most `n`. Each grouped path therefore weighs
at least `(100/109)^n`. For each fixed number of blocks and starting
vertex there are at most `(109/100)^n` such paths. The initial window,
fewer than `k` leftover gaps and two partial endpoints add only constant
factors. The number of possible block counts is at most `n+1`.

This argument also covers all finite paths in the full width-30 graph.
A path visits each strongly connected component at most once, with a
single sample in each acyclic component it visits. The graph is fixed,
so there are only constantly many choices of the component sequence
and polynomially many choices of segment lengths as `n` grows. Multiply
the bounds for the segments to obtain at most
`poly(n) · (109/100)^n` distinct sample words. This asymptotic estimate
can have a very large polynomial prefactor.

## From samples to the initial row

Given `2n+1` alternating center samples from low, the immediate left
neighbor equals `1-q` on each low tick and 1 on each high tick through
tick `2n-1`. This follows by solving the center update for the left
input. Iterating the same identity
`left(t) = center(t+1) XOR (center(t) OR right(t))` recovers one
additional site to the left per available tick. Thus the `n` samples
of `q` determine the `2n` nearest initial left sites. For an odd number
of ticks allow one extra free site. This gives the claimed bound since
`109^8 < 2 · 100^8`.

The same rate bounds temporal word growth in any fixed finite strip
at or left of an alternating column. Recovering a fixed number of
columns costs only a constant number of extra samples. For the metric
where a common prefix of length `m` gives diameter at most `2^-m`,
the left rays admitting eventual alternation have Hausdorff dimension
at most `log₂(109/100)/2`. For a fixed onset the earlier center and
left-neighbor samples add only finitely many choices before recovery.
Take the countable union over onsets. A small dimension leaves room
for exceptional rows, including the possibility of a particular finite
seed.
