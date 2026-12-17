# Short halt words on the padded width encoding

**Every padded eight-rule seed produces all 16,384 spatial words of
length 14 and all 32,768 single-site time words of length 15.** This
holds even on divergent CM2 inputs. On each seed a common positive
period reproduces all the witnesses by translating them equally far
to the right and into the future.

[TrackSnapshotCook.simultaneous](../../../Rule30/TrackSnapshotCookAll.lean)
proves this for any table with at least eight rules and every input,
including the empty word. A freely located marker whose mere
occurrence signals a halt must therefore have length **at least 15
in space or 16 in time**. The bound applies to any family of markers
when any one of them suffices to trigger the signal.

The theorem leaves open longer words absent from the single-one
orbit, tests tied to a site or date, and more structured events.
In particular the [width observer](../../../Rule30/TrackPairReadSnapshotTheorem.lean)
uses the trimmed current row's length to decide when to test a specific
interval relative to its right end. The proof below concerns tests
that can fire anywhere.

## Two explicit false positives

Let W be the initial position of the [single live cell](../../../Rule30/TrackPairReadSnapshotWidth.lean)
added to the west of Queue. [Cook's two Rule 110 words](../../general/cook/README.md)
have the following witnesses in the Rule 30 orbit of **every** padded
installation, with any number of rules.

| Word | Read order | First sample of this witness | Last sample |
| --- | --- | --- | --- |
| `01101001101000` | left to right | tick 73, W + 11 | tick 73, W + 24 |
| `110101010111111` | oldest to newest | tick 199, W + 90 | tick 213, W + 90 |

[TrackSnapshotCookWord](../../../Rule30/TrackSnapshotCookWord.lean) checks the
literal strings in the single-one orbit. The spatial witness only
needs sites W − 62 through W + 97 at time zero. The temporal witness
needs W − 123 through W + 303. Both intervals contain just the added
one. [Together](../../../Rule30/TrackSnapshotCook.lean) shows both occurrences
recur jointly, preserving their relative positions and dates.

Take the CM2 program `incY, decY 0` at entry zero. Every pair of steps
restores the starting state. For **all** initial counter values,
[falseAlarms](../../../Rule30/TrackSnapshotCookCM.lean) proves that the actual
width observer remains silent on every row while both words recur.
This exhibits the difference between the two observation criteria
on the very same physical seed.

## The single-one cone

Write H = 8 to the power of the input length, P for the program's
strobe period and A for the initial Queue launch number. The original
Queue begins at −2 − 2PA, and W = −2 − 32PH. Since A ≤ H, their
separation is at least 30PH. The strobe satisfies P ≥ 32, and with
at least eight rules P ≥ 4096. Thus the available separation is
at least 960 sites in general and 122,880 for an eight-rule table.

At tick t, the pixel at W + i has the same value as site i in the
single-one orbit whenever W + i + t precedes the original Queue.
For a length-n marker on either axis it suffices that i + t + n
does not exceed the separation. The [cone and copy lemmas](../../../Rule30/TrackSnapshotCook.lean)
apply to the actual finite encoder. The blank eastern exterior gives
[recurrence of every suffix in the right-moving frame](../../../Rule30/CookReturn.lean).
A single such suffix contains the samples of all the short-word
witnesses, so their common recurrence survives even after the two
initial cones overlap.

The separation also grows without bound with the input length.
[Excludes](../../../Rule30/TrackSnapshotCookCM.lean) uses this to rule out
**every finite marker ever seen on the single-one orbit**, regardless
of its length, as a sound and complete unanchored halt test on either
padded Fixed or padded Twin. For any such marker all sufficiently
large initial X values suffice to reproduce it, even on a fixed
divergent program. This argument requires no assumption about which
long words actually occur on the single-one orbit.

## Finite certificate

| Axis | Width | Distinct words | Start by tick | End by tick |
| --- | ---: | ---: | ---: | ---: |
| Space | 14 | 16,384 | 491 | 491 |
| Time | 15 | 32,768 | 739 | 753 |

These dates are upper bounds. The [generated table](../../../Rule30/TrackSnapshotCookTable.lean)
stores only proposed locations, grouped by tick. Each integer has
a low byte for the number of sites, followed by ten bits per site.
At tick t, a field v names site −830 + t + 30 + v relative to the
isolated one.

[Mask.sample and Mask.complete](../../../Rule30/TrackSnapshotCookMask.lean)
justify the check. For spatial samples the kernel evolves a packed
row on right-moving rays and extracts 14 consecutive bits. For
temporal samples the rays are spaced 15 bits apart. Each successive
time slice is shifted 16 bits, compensating for one ray of drift
and advancing one time bit. The 15 bits of a field then describe one
stationary site.

For each candidate location the kernel sets the bit indexed by the
word it reads. The two resulting masks equal the all-ones masks of
the required sizes. The proof uses `decide +kernel`. No trust in the
generator or its choice of locations is required. Shorter words follow
by taking prefixes. [Universal and minimum](../../../Rule30/TrackSnapshotCookAllCM.lean)
specialize the result to actual CM2 inputs.

## Reproduce

```sh
lake build Rule30.TrackSnapshotCookAllCM
python -m research track_snapshot_cook
python -m research track_snapshot_cook --lean | cmp - Rule30/TrackSnapshotCookTable.lean
python -m unittest discover -s tests -p 'test_track_snapshot_cook.py'
```

The Python search uses the scalar eight-entry Rule 30 table. The tests
replay every proposed word independently with a packed update moving
west. They also check the literal words with extra sites just outside
the protected interval and show that changing the western endpoint of
either initial cone flips the corresponding boundary sample.
