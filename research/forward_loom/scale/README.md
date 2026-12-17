# One site chooses the direction of a stationary count comparison

Place two arbitrary binary words u and v on either side of a dash.
Set one additional site to s. Watch sites −64 through 0 on every
ordinary tick for the 65 bits of 0x146d26657d986d44, with the lowest
site first. The detector reports exactly when **u has fewer copies of
s than v**. On equal-length words the site therefore chooses between
the two strict orders of their one-counts. A tie is permanently silent.

Import `Rule30.ForwardLoomScaleLayout`. In `Rule30.ForwardLoom.Scale`,
`correct`, `singleton` and `direction` give these claims. At fixed u, v
only the pin distinguishes the two entire initial rows. The western
tail alternates and the eastern tail is zero. Any other continuation
strictly above the pin also works.

## More than two words

A 0 or 1 tests the currently stored bit. A dash flips it. Take any
such script with r tests and g dashes, an arbitrary threshold k and
the initial pin s. Let h be the number of matches against the stored
bit. `Ready.result` proves that the same detector reports exactly
when h < k. In the two-word comparison k is the length of v. The
dash makes the second part count opposite letters.

The bit and score change during the [Weave](../weave/README.md)
run. To build the row, place 27 copies of the corresponding literal
packet for each test, one Turn per dash, then one Erase. Finish with
3k Weigh blocks. All of these are literal cold fields, in order of
traversal from east to west. The lower timing stripe is prepared by
inversion against the common idle clock. The numbers below depend
only on the script shape and k.

~~~text
Pin      = 1165 + 24732r + 288g
Cutoff T = 1085 + 80163r + 954g + 4203k
Phase    = 39 + 2457r + 32g + 81k  (mod 34)
~~~

The patch lies in [−4T, Pin] inclusive. `board` preserves the given
upper row from the pin onward. `layout` proves all three formulas.
`separate` and `turn` prove independence of the lower field and
the outcome of changing just the pin in the prepared row.

## Why the detector works

A match contributes 918 ticks to the accumulated delay. The final
Weigh blocks displace the pulse west by 306 ordinary sites each.
After 3h + 2 such crossings the leading edge would be at site zero.
When h < k there is at least one unused block immediately below the
edge. Its last 64 cold bits and the first live bit form the detector
word. This proves a hit at

~~~text
3887 + 80163r + 954g + 4203h.
~~~

An earlier hit on a positive row need not be excluded for this result.
When h ≥ k the final crossing is at least 612 ticks after T. The last
24 bits of the detector never occur inside any idle blocks or across
their joints. The light cone and the exact Weave delays exclude that
suffix on the entire early approach. In the final 23 ticks, a match
would contradict the alternating stripe reached at T. The stripe
then excludes every later hit. No observer supplies an enable bit,
a clock or a decision during either run.

## Replay

~~~sh
python -m research forward_loom_scale 1 1 0
python -m research forward_loom_scale 1 1 1
python -m unittest discover -s tests -p test_forward_loom_scale.py
~~~

These two inputs differ at site 25897. The first reports at 84050.
The second stays silent. The replay checks every tick through T+12
on the exact detector cone, preparing only the needed western rays.
The infinite-time proof is in Lean.

This circuit accepts a single live input pin on a prepared row.
The comparison by itself does not find a cyclic tag launch.
