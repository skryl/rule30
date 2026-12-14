# Counts and spacings in a candidate periodic tail

Suppose the center trace from a single black cell has period `p > 0` after some arbitrary time `T`. Count ones and zeros in any complete period, including when `p` is a multiple of the least period. These results give necessary conditions. They leave eventual alternation open.

| Theorem in `Rule30.Center` | Necessary condition |
| --- | --- |
| `center_three_in_28` | Arbitrarily late 28-tick intervals contain at least three ones. |
| `center_three_in_24` | Arbitrarily late 24-tick intervals contain at least three zeros. |
| `center_three_ones`, `center_three_zeros` | Every period of length at least 28 has at least three ones. Every period of length at least 24 has at least three zeros. |
| `center_zeros` | Every period of length at least `24 · 3^k` has at least `k+3` zeros. |
| `center_high_distance` | For each positive integer `m`, two ones in the infinite tail occur at distance `d` with `m ≤ d < m + Burst.separation m`. |
| `center_high_weight` | Write `H(0)=1` and `H(k+1)=H(k)+Burst.separation(H(k))`. If `p+1 ≥ 2H(k)`, the number of ones `w` satisfies `w(w−1) ≥ 2k`. |
| `center_high_weight_bound` | For each fixed upper bound `n` on the number of ones, the candidate period length satisfies `p+1 < 2H(n(n−1)/2 + 1)`. This bound grows very quickly. |

Thus for either symbol and every fixed count bound there are only finitely many candidate words. All results above also have general versions for any column of any configuration with a leftmost black cell.

## Three ones

Suppose every pair of successive gaps between ones contains at least 26 zeros in total. After four gaps, the right neighbor's response at a low sample is predictable. In the zero run after a one, it stays low for the length of the preceding zero run truncated to two ticks, then remains high until the next one. This would make the left neighbor periodic too, contradicting the moving edge.

`CenterTwo.lean` verifies this prediction with 12 right cells. The set `pattern n` checks the first `n` low responses and the following high response. The function `safe B a` computes states known to reach a prescribed set `B b` after the next gap of `b` zeros and the next one. It requires `a+b ≥ 26`. For gaps of 26 or more, an invariant set closes the check over all additional zeros. Working backward four gaps gives the full initial set, including arbitrary choices of the exterior bit at every tick.

## Three zeros

Take a late tick when the left neighbor fails to repeat. The observed bit must be zero. If the preceding 23 observed bits are all ones, the right neighbor is forced low. If there is just one zero among them, write `g` for the number of intervening ones. The right neighbor is forced high exactly when `g` is 0, 2, 4, or 6. Either case again forces the left neighbor to repeat. `CenterZeros.lean` verifies the second case on seven right cells. Adding disjoint earlier intervals from `low_distance` sharpens the logarithmic count bound.

## More ones at large scales

If distances in `[m,m+Burst.separation m)` were absent, all ones would be grouped into bursts of width at most `m`, separated by at least `Burst.separation m` zeros. The burst theorem then rebuilds an alternating prefix before each new burst, even when the bursts differ. This forces periodic responses at all sufficiently late low samples.

Apply the distance result to `m=H(j)` for `0 ≤ j < k`. The resulting intervals are disjoint. When `p+1 ≥ 2H(k)`, each chosen distance is strictly below `p/2`. There must therefore be at least `k` distinct unordered pairs of ones per period. `CenterHigh.lean` formalizes this count by summing ordered pairs over forward and backward circular distances.

To check all three modules, build `Rule30.CenterHigh`, `Rule30.CenterTwo`, and `Rule30.CenterZeros` with Lake. The finite checks use `decide +kernel`. No generator or external certificate files are required.
