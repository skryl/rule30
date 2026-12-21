# Routing optional swaps with a width-independent bound

A switch has two designated labels and one enable bit. When enabled
it interchanges the labels. Otherwise it leaves every label alone.
The labels may be far apart. Starting at x, does a given list of
switches end at z?

The [physical theorem](../../../Rule30/ComplexityPermuteSwitches.lean)
works at every finite width, with any finite list of switches.
Fix the topology and the endpoints. **Every variable cell copies one
enable bit unchanged.** The same bit can drive several switches. One
timed output cell gives the answer. A separate initial layout makes a
fixed stationary word appear at some time exactly on a yes instance.
Each uses one unmodified Rule 30 orbit.

Let S be the number of switches and choose the least d ≥ 0 with
2ᵈ ≥ S. The timed construction takes at most

```text
6,792 + 2,379,780 × 2^(d(d+1)/2) ticks.
```

This bound is independent of the label count. It measures the physical
run once the topology is known. It is quasipolynomial in S. The
[polynomial-cost conditional reduction](SWITCH.md) would require a
different physical capability. The present result leaves L-hardness
of explicit prediction open.

## Where the saving comes from

The [permutation program](PERMUTE.md) asks about two possible
destinations with opposite signs. In a product of two halves L and R,
there is no need to visit every possible midpoint. Instead, work
backwards through R starting with the two destinations. At each
optional switch keep the existing set. If exactly one of its labels
is present, add the other one. This calculation never looks at an
enable bit. It is a property of the wiring.

[One switch adds at most one label.](../../../Rule30/ComplexityPermuteSupport.lean)
If R has length 2ⁱ, the candidate set thus has size at most
Bᵢ = min(N, 2ⁱ + 2) on N labels. Outside it, the requested action
is the identity. Each present target still has exactly one preimage
among the candidates. Consequently [the same correction](../../../Rule30/ComplexityPermuteShort.lean)
removes their total contribution even if the actual midpoint lies
outside the list.

At a leaf, the query specifies two actions of the five-state register,
one for each switch setting. Both are powers of one chosen permutation.
The [thirteen-command library](../../../Rule30/ComplexityPermuteGate.lean)
implements every such ordered pair using constants and the positive
enable bit. A test of the disabled case therefore needs no complemented
initial input. The library covers all four register modes, all four
choices of group element and nine ordered pairs of signs in each case.

## Physical size

Add identity switches at the end to reach 2ᵈ slots. The [program](../../../Rule30/ComplexityPermuteNetwork.lean)
fills unused candidate slots with identity words so queries at the
same depth have a common length. The number U of thirteen-command
words obeys

```text
U(0) = 1
U(i+1) = (2Bᵢ + 1) U(i) + 1.
```

[The length proof](../../../Rule30/ComplexityPermuteBound.lean)
gives 13 U(d) + 1 instructions and 6,792 + 88,140 U(d) ticks.
For comparison, these are the timed command counts when the number
of labels and the number of steps both equal S.

| S | Arbitrary permutation layers | One optional swap per layer |
| ---: | ---: | ---: |
| 4 | 1,366 | 950 |
| 8 | 78,301 | 12,351 |
| 16 | 18,344,716 | 259,364 |
| 32 | 17,676,302,491 | 9,596,445 |
| 64 | 69,664,137,010,666 | 662,154,650 |

The two columns describe different layer capabilities. Replacing
one arbitrary permutation by many optional switches also changes S.

For [the uniform bound](../../../Rule30/ComplexityPermuteGrowth.lean)
replace each Bᵢ by 2ⁱ + 2 and call the resulting sequence V.
Write q = 2ⁱ and G = 2^(i(i+1)/2). From i = 4 onwards the invariant
(q + 6)(V(i) + 1) ≤ 27 q G propagates because
(2q + 6)(2q + 5) ≤ 4q(q + 6). The four smaller depths are checked
directly. This gives U(d) ≤ 27 × 2^(d(d+1)/2).

[The proven command lookup](../../../Rule30/ComplexityPermuteLookup.lean)
descends into just one child at each split. It scans the predetermined
right-half wiring to find possible predecessors. No enabled switch
is evaluated in this step. Keeping the wiring fixed is essential
to the positive projection statement.

## Reproduction

```sh
lake build Rule30.ComplexityPermuteSwitches
make orbit_fast
python3 -m research.general.complexity.switches
python3 -m research.general.complexity.switches --alarm
python3 -m research.general.complexity.switches --four
python3 -m unittest tests.python.general.test_complexity_switches
```

The two-switch test routes from 0 through label 1,000,000 to 1.
Only three labels participate. In AVX-512 replays all four inputs
give the required answer at site −294,653 at tick 711,912. The
cell is high only when both switches are enabled.

The [tests](../../../tests/python/general/test_complexity_switches.py)
also reconstruct the Lean command table, check both settings on every
entering label, enumerate enable assignments on small networks, and
look up individual instructions for a 4,096-switch topology.

In the stationary layout for the same two switches, the first match
on input 11 was at tick 2,041,102. All three other inputs stayed
quiet through the native cutoff of 2,041,150. The proof excludes a
match at every tick on those inputs.

With four switches and sixteen labels, the route 0 → 7 → 12 → 6 → 1
needs two recursive doublings. The 950 commands gave a high on 1111
and a low on 1101 at site −2,665,723 and tick 6,441,012 in AVX-512.
