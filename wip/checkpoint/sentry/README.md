# Sentry receiver checkpoint

The integrated proof and replay are in [WATCH_HEAD_SENTRY.md](../../../research/watch_head/sentry/README.md).
The one-rule program copies a one and drops a zero. For the two one-symbol
inputs the fixed 01 at sites 0 and 1 first appears at tick 25,310 on one and
never appears on zero. The generated symbol at tick 3,136 controls the
verdict. A separate one-cell diagnostic at its writing site, or at site 29
on tick 17,233, can reverse the result. The earlier recurring receiver
theorem tests 0110 at sites 25 through 28. This word alone can give a
false positive. The 16 Sentry modules passed the Lean build, 87 public
theorem checks and eight replay tests. The first marked one on this
example is already on the initial tape. General cyclic tag halting remains
open.

## Unfinished follow-up

The experimental results below are numerical. The additional
`WatchHeadSieveTable.lean` draft passed the finite kernel check for a
20-tick cycle fixing sites 1 through 26 and keeping a mask of allowed
values on the next five sites. The companion `WatchHeadSieveLift.lean`
is unfinished. In `follows`, rewriting `trip` inside a dependent conditional
failed. A possible next step is to establish the equivalence between
`trip t x` and its 31-bit truncation, then split the conditional.

The candidate new test watches 10100 at sites 22 through 26. At tick 15
of a cycle it samples site 27. A one should produce the first match one
tick later. A zero should allow return to the same 26-cell controller
after 20 ticks, with higher data updated under the low-first line
0xF771F. The intended proof would lift the finite table to arbitrary
upper words and then connect it to the original 28-cell receiver.

On the one input, the first 0110 at 17,239 is followed by a restoration
of the 28-cell receiver at 17,260. After 369 more idle rounds, another
0110 occurs at 24,659. On zero the first 0110 occurs at 22,159.
Flipping just site 26 on the latter contact of each input separately
gives a permanent-silence prefix at 24,910 on one and first 01 at 22,696
on zero. These are interventions. The corresponding ordinary traces
are unedited. The new 10100 appears on both inputs, so it would still
require an additional qualification. No proof here routes the first
genuine marked event after arbitrary prior commands.

## Commands

From the repository root, the completed package can be replayed with

```sh
make orbit_fast
python3 watch_head_sentry.py --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_sentry.py -v
```

Run the exploratory scripts from this checkpoint directory.

```sh
cd wip/checkpoint/sentry
export PYTHONPATH=../../..
python3 r30-head-pins.py
python3 r30-head-cut.py
python3 r30-head-guard.py
python3 r30-head-couple-check.py 15 7e4a 17220
```

`pins` prints separate single-cell experiments. Negative times identify
entry into the safe set. `cut` and `guard` explore reduced controllers.
The other Python files explore candidate trajectories, recovery and
possible local tests. Four helper references were made relative to this
directory. The C++ files are search sources only. `coupler` uses AVX-512,
`duration` and `Five` sample waiting times, and `closed` and `frontier`
check finite prefix sets. None of the exploratory searches is an
infinite-time proof.
