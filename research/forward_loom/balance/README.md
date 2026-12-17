# A physical pulse compares for inequality

The [Scale](../scale/README.md) marker at sites −64 through zero
can now check whether a score **differs** from a threshold. The
script, its moving state, the pin and the detector are unchanged.
Only the western region below the last block is different.

For any script with r tests, g turns and threshold k, set

    T = 1085 + 80163 r + 954 g + 4203 k.

Write h for the number of successful tests against the changing
state. Every tick of ordinary Rule 30 is observed. All higher
extensions of the one-site input are allowed.

| Condition | Physical report |
| --- | --- |
| h < k | A crossing at 3887 + 80163 r + 954 g + 4203 h |
| h = k | No hit ever |
| h > k | Exactly one hit, at T + 1224 |

The early time is a witness. The other two rows specify all ticks.
`ForwardLoom.Balance.unequal` compares the selected letter counts
in two independent binary words, with script u, turn, v and threshold
the length of v. Changing the initial selector changes only one site.

## The second test

For h ≥ k the bottom moving ray is still idle just before T+612.
At that tick the pulse changes site 612 from one to zero exactly
for h = k. The gap from −611 through 611 is then all zero, and −612
holds a one. These two edges converge at speed one. At T+1224 they
write the complement of the tested bit to site zero, the last bit of
the detector. The other 64 cells now spell the remainder of its word.

This is an actual second contact. In a diagnostic orbit, flipping
only site 612 at T+612 interchanges equality and late reporting.
`Balance.intervention` gives the entire later history after that
edit. No alteration is made in the ordinary construction.

For earlier silence, a 1223-bit word certifies the last 635 wait
ticks on the unique inverse leading to the gap. The kernel checks
the forward trace and the two boundary rays. A short overlap
exclusion handles the final meeting. Afterwards a protected Flare
field excludes the marker for all continuations. The western tail
has period 143.

## Literal reflection instructions

For a word x over U and D start the signed value z at zero.
U decrements z and D replaces z by −1−z. Use the following script.

* Put a single 1 test first.
* Replace U by `1111` and D by `0000-`.
* Put one additional dash for every U at the end.

There are exactly 4|x|+1 tests and |x| turns. Use threshold 2|x|.
The physical pulse itself flips its current state on the dash in
each D. The final dashes use no score. With initial pin b and state
s before the final dashes, the score is

    2|x| + b + 2z · (−1)^s.

Thus the marker occurs exactly for z ≠ 0 or b = 1. No running sign,
signed total, equality test or comparison is needed to place the
instructions. This is the single-record arithmetic of the sparse
tag program. Here the pin is an independent bit. The theorem
alone does not connect it to a Queue command.

Import `Rule30.ForwardLoomBalanceCompare`. The Python replay for
the late case is `python -m research forward_loom_balance 1 0 1`. Add
`--flip` for the diagnostic. The Lean results give the all-time
claims.

    python -m unittest discover -s tests -p test_forward_loom_balance.py
    lake build Rule30.ForwardLoomBalanceCompare
