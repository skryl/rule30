# How deep must a moving detector look?

For the [guarded compiler](../sentinel/README.md), a fixed distance
behind the moving program header cannot suffice to recognize halting.
This holds even if the detector is given the input length and can use
every ordinary tick, including tick zero, and all cells to the east.

Take the single cyclic tag rule `1`. On these equal-length tapes,

| Tape | Source outcome |
| --- | --- |
| `0ⁿ0` | Empty after exactly n + 1 commands |
| `0ⁿ1` | One bit regenerates forever |

the first differing ray, looking west from the header, is **tap
32 + 48n**. Every cell strictly east of that ray agrees for all time.
The ray itself differs forever. These are ordinary Rule 30 rows in
the mounted construction. Each orbit uses its own program header
as moving coordinate zero. The statement does not supply the absolute
mounting station or the initial age as side information.

## Why that number is exact

One guarded symbol contributes two 24-cell records. The initial
literal encoding has a leading one. In the second record a data bit
moves a one from offset 6 to offset 7, counted from zero. After n
symbols that changes the least differing body digit at
`1 + 48n + 24 + 6`. The binary age doubles the body, adding one
to that digit. For equal-length inputs the higher records cannot
alter this digit. The physical clock turns the first differing age
digit into the rightmost differing ray. Rule 30 preserves that
difference and agreement above it in the moving frame.

This argument works for the first unequal symbol anywhere in two
equal-length tapes, even with arbitrary later data. Consequently,
on inputs of length n + 1 the n + 1 taps `32 + 48i` for `0 ≤ i ≤ n`
already determine the input at tick zero. Comparing those cells with
the all-zero encoding decides this particular echo program. This
upper bound reads the literal input and supplies no runtime halt
event. The matching lower bound applies to arbitrary predicates of
the observed history, with no finite-memory assumption.

The proof leaves open a stationary alarm, observation at a different
velocity, a detector that goes deeper as the input grows and
alternative input encodings.

## Verification

All six modules extend the `Rule30.CopperGuardSentinel` prefix.

| Suffix | Main theorem |
| --- | --- |
| Prefix | `together` gives a common moving strip for any program and shared input prefix |
| Cut | `separates` identifies the last-symbol difference at every ordinary tick |
| Blind | `blind` excludes all fixed header-relative lower cuts |
| Depth | `necessary` proves the depth bound in the installed clock's tap numbering |
| Readback | `sharp` handles an arbitrary first unequal symbol and unrelated suffixes |
| Boundary | `inject` and `attained` establish the matching upper bound |

```sh
lake build Rule30.CopperGuardSentinelBoundary
python3 -m research copper_guard_sentinel_depth
python3 -m unittest discover -s tests -p test_copper_guard_sentinel_depth.py
```

The independent finite replay checks the age arithmetic and the
regenerated tape for all binary inputs through length seven, including
10,795 unordered pairs of distinct equal-length inputs. The all-time
physical statement is proved in Lean.
