# How much history must a Rule 110 packet carry?

Two input rows, `01011` and `01101`, both become `11111` under
one Rule 110 update with zero backgrounds. They agree everywhere
after that update, including the infinite exterior. In Rule 30
the rightmost difference travels one cell east per tick forever.
Where can the information go?

**A synchronized packet must leave room for at least two bits
of history per five logical cells, up to an additive constant.**
This sets a width limit on two existing designs if we keep their
current timing and require clean returns. The limit applies even if
the code is nonlinear, depends on the entire input, uses many sites
per digit, and leaves arbitrary debris beyond the returned packet.

| Design | Ticks T | Shift d | Available edge bits | First width ruled out | Colliding inputs at that width |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Four-site ring](../../double_relay/reel_four/README.md), periodic logical boundary | 5 | −3 | 8 | 20 | 277 |
| [Three-site strip](../../double_relay/reel_three/README.md), zero logical neighbors | 6 | −4 | 10 | 25 | 1,081 |
| Same strip timing, retaining the whole logical successor including the exterior | 6 | −4 | 10 | 27 | 1,081 |

These are **upper bounds**. They do not give constructions for
widths 19, 24 or 26. The two working machines have widths four and
three, respectively. [Try the strip](https://rule30.computer/#circuits?demo=growth&mode=strip110&t=12).

## What the bound assumes

1. All n-bit inputs use distinct Rule 30 initial rows. They agree
   outside one finite interval [L,H). Its length can depend on n.
2. At a common tick T the packet occupies [L+d,H+d). Whenever two
   logical successors agree, both returned packets agree except
   possibly at g fixed sites. For a clean return g is zero.
3. Nothing is required of the physical row outside that interval at T.
   Neither the initial background nor any method of reading the packet
   is prescribed.

In particular this test covers a return to a unique code for each
logical successor. It also allows a state-dependent choice among
history strings at the g reserved sites. It tests only the first
update. Reusing one returned packet indefinitely requires more.

## Where information survives

If two encoded inputs differ last at j, then at the next tick their
cells at j+1 have the same center and right inputs but opposite left
inputs. Rule 30 computes left XOR (center OR right). The two answers
differ, and everything farther east still agrees. After T ticks their
last difference is at j+T.

This puts the surviving difference in [L+T,H+T). Either it lies
inside the returned packet at a reserved site, or it lies at the
exposed end of that translated interval. There are at most |T−d|
possible sites at that end. Thus **the same g+|T−d| physical sites**
distinguish every pair of histories with a common logical successor.
The [Lean proof](../../../Rule30/Simulation110Capacity.lean) packs those bits
and applies the pigeonhole principle. It does not assume that the
initial code or the returned packet can be decoded locally.

## Counting collisions

Let f(n) count tilings by `01` and `011`. The initial counts are
1, 0, 1 and f(n+3) = f(n+1) + f(n). Each tile starts in zero and
ends in one or two ones. Every position updates to one. Both
exterior tails stay zero. [Simulation110Loss](../../../Rule30/Simulation110Loss.lean)
constructs distinct indexed inputs and proves these updates.

- On the full line, dropping the common leading zero of a tiling
  of length n+1 gives f(n+1) inputs that agree on the entire next
  row, including the extra high at −1.
- A strip discards that extra site. Both the original f(n) words
  and the f(n+1) words now agree, giving f(n+3) inputs.
- For a ring of n ≥ 3 cells, take the original words, rotate them
  right once, and also rotate words starting in `011` left once.
  The three sets start with `0`, `10`, and `11`. They contribute
  2f(n)+f(n−3) inputs, the Perrin number for n.
  [Simulation110Ring](../../../Rule30/Simulation110Ring.lean) checks wraparound
  and disjointness, including the limit for a five-tick return.

Writing b = g+|T−d|, Lean proves 2n ≤ 5b+6 on the full line,
2n ≤ 5b+2 on a strip, and 2n ≤ 5b+3 on a ring with n ≥ 3.
For the usual causal shift |d| ≤ T, a clean full-line return
therefore needs T ≥ (n−3)/5 ticks.

## Consequences for the search

Use the limit to reject a proposed clean packet before searching
for its physical code. A wider design can spend more time, keep
a growing history region, or expose values at staggered positions
and times. Another option is to restrict the source to a set of
reachable programs whose histories have fewer collisions. A
universal simulation might use any of these options. The theorem
does not exclude Rule 30 universality or an intrinsic halt signal.

## Reproduce

```sh
lake build Rule30.Simulation110Ring
python -m research simulation110_capacity 20 ring 5 -3
python -m research simulation110_capacity 25 strip 6 -4
python -m research simulation110_capacity 27 line 6 -4
python -m unittest discover -s tests -p test_simulation110_capacity.py
```

The Python check counts paths in the four-state graph of adjacent
bit pairs directly from the Rule 110 truth table. The tests also
enumerate short words, compare with the tiling counts through 256
cells, and inspect the physical history left by the two working
Rule 30 packets on three different eastern backgrounds.
