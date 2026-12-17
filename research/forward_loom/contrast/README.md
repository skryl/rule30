# The observation that survives a failed alarm

Use the unchanged [fixed-period Queue](../phase/README.md)
layout. At the positive tie, flip the one physical tap at the
launch of the first marked command. This is a separate diagnostic
run. There are three different tests.

| Test | Unedited | Diagnostic |
| --- | --- | --- |
| Stationary `0011` at sites −2 through 1 | First hit at the proved positive time | Silent forever |
| Complete raw Queue parse with head one at contact | Command N+3 with the actual generated tape | None, at any address |
| Reconstruction from the upper band at contact | Command N+3, marked, with the actual generated tape | Identical answer |

The upper reconstruction decodes input and elapsed time, then
inverts the *expected* Queue rank. It can still infer what the
original source would be doing. Its answer on the diagnostic
does not certify the manipulated row as a source state.

Import `Rule30.ForwardLoomPhaseContrast`.
`SparseTag.Tuned.contrast` proves these three conclusions
together. `survives` proves that the same passive input and
elapsed-time reconstruction continues to succeed after the edit
at **every** later ordinary tick.

## The actual tap

For any calibrated raw Queue, change the cell at tap j+1 at a
genuine high-head launch of address j. Arbitrarily change lower
cells too. Every higher cell must stay fixed. Then no complete
raw parse with head one remains at that instant. This is
`Fast.Clock.erased`, independent of the sparse-frame family.

At an earlier proposed address, the required first nonzero digit
is absent. At a later address, digit j would have to be zero.
Both contradictions use only the untouched higher band. At
address j every proposed high-head tape would require the old
bit at tap j+1. The edit removes precisely that possibility.

## What the upper band retains

`Tuned.unique` separates all unedited inputs and ordinary times,
including times after a report. `single` makes the fixed-period
simulation single-valued. The external algorithm `recover` takes
the rightmost-one position and a finite word read inwards from
there. The required width for `history` is the upper band's
distance from the contact ray to that last one. It depends only
on N. The sample stops **before** the tap. It can decode the
same history even if every site at and below that ray is changed.
The rightmost-one position is supplied. There is no uniform
window width over all inputs. At actual launches `readLaunch`
recovers the command count, phase and tape. That theorem assumes
the launch time relation.

To separate the histories, align the upper bands using the
rightmost ones. Their ordinary phases agree modulo 2^k for
each common available precision k. The geometry absorbs the
length-dependent part of the initial rank. The remaining label
has three terms.

```
label(N,m,b) = bias(N) + 286 (padding(N) + 2^(N+1) m)
             + 2^(116+42m) × 262143
             + (0 if b else 2^32 × 134217727).
```

The last term distinguishes b before reaching any length
marker. In the first term with its padding, bits 1 through N
vanish and bit N+1 is one. The middle-frame correction starts at
bit 116+42m. This position can never equal a length marker since
N is a multiple of 14. Therefore any two such corrections agreeing
below the smaller length marker agree at that marker as well.
The length digit is still decisive. Given N and b, the remaining
variable terms strictly increase with m and fit the available
precision. Length and m fix n. The edge now determines time.

None of these observations arms or modifies the physical
detector. This remains a decidable family with one prescribed
contact. Intrinsic universal cyclic tag halting remains open.

## Checks

```sh
python -m unittest discover -s tests -p 'test_forward_loom_contrast.py'
python -m research forward_loom_contrast
```

The Python test checks separation for sample biases and performs
a small raw Queue edit with a separate short-distance detector
replay. The all-length conclusions use Lean.
