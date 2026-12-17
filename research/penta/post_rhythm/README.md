# A stationary oscillator sees the first western difference

There are two obstructions to putting a fixed receiver east of an incoming computation. The first concerns **actual compiled two-counter inputs** and exact repetition of a column. The second covers **arbitrary finite spacetime alarms** with any fixed eastern hardware, under the stronger assumption that a raw input block is free to vary.

## False breaks on genuine nonhalters

[Rhythm.no_detector](../../../Rule30/PentaPostOscillator.lean) rules out detecting halting by the first failure of a period at a fixed site of the [stationary Post installation](../post/README.md). The station, warm-up and positive period can be arbitrary. It suffices to consider one CM2 program, [Example 3](../../../Rule30/TwoCM.lean), with registers `(0,y)`. Every such input is nonhalting. The compiled raw input length `N(y)` is [strictly greater than y](../../../Rule30/PentaPostMeasure.lean).

Fix any site `i`, warm-up `T` and upper bound `K` on possible periods. [Rhythm.compiled](../../../Rule30/PentaPostOscillator.lean) gives a single control for which the external decoder stays silent forever but **every** positive period up to `K` fails at that site. Each comparison starts at or after `T` and finishes by the first arrival time `i + N(y)` on this input. The input can be chosen from just two controls, `a = T + 2K + |i|` and `b = N(a)`.

This also works when each control changes an arbitrary common background first at site `-N(y)` and possibly anywhere to its west. For instance, XOR the installed row with a fixed background. The comparison then concerns the modified dynamics. The decoder's correctness theorem applies to the original blank-background preparation only.

### Why the break is forced

Two rows agreeing strictly to the east of a differing bit send their first disagreement east at exactly one cell per tick. This is [left permutivity](../../../Rule30/Front.lean). The controls above therefore agree at the station up to their first disagreement at `D = i + N(a)`. For a single common period `p`, compare the shared previous sample at `D-p` with the two different values at `D`. At least one comparison fails.

Even if the candidate periods differ, say `p` and `q`, agreement at `D-p-q`, `D-p` and `D-q` would force agreement at `D` if both repetitions continued. [Rhythm.pair](../../../Rule30/PentaPostRhythm.lean) proves this finite bound. It permits arbitrary phases.

This argument compares two distinct installations directly. The [Track heartbeat argument](../../track/heartbeat/README.md) compares columns of a single master evolution. Here no conclusion about eventual periodicity of an individual isolated column is required.

### Limited room for eastern decorations

Suppose all preparations agree strictly east of `i+L`, but input-dependent setup is allowed anywhere else. Two rows that settle by `T` into periods at most `K` must be identical if they agree at the `T+2K+L` cells from `i-(T+2K)+1` through `i+L`. Otherwise their rightmost difference would force a break. Thus at most `2^(T+2K+L)` different rows can be quiet. The [capacity bound](../../../Rule30/PentaPostCapacity.lean) works on arbitrary western half-lines.

[Rhythm.decorated](../../../Rule30/PentaPostDecoration.lean) lets the eastern side of each compiled control vary within this fixed bound, preserving the initial cells at and west of zero. Some arbitrarily large nonhalting control still defeats every proposed bounded period after the common warm-up. This leaves open unbounded eastern data, input-dependent warm-ups without a uniform bound, and nonperiodic silent traces.

## What a free western block can imitate

Now suppose an arbitrary word of length `n` is installed directly west of a station, the nearest bit at distance `D`. The entire initial row to the east of this word is fixed for that length. It can contain any oscillator or receiver. Use the one-rule tag table with appendant `1`, whose only halting words contain no ones.

* [Entrance.break_first](../../../Rule30/PentaPostPort.lean) forces a mismatch at the very first contact on some nonhalting word, for any positive period at most `D` and `n ≥ 2`.
* [Entrance.decision](../../../Rule30/PentaPostRelay.lean) extends the [finite-state bell obstruction](../post_bell/README.md) to this geometry, even if the detector is first armed at the arrival time.
* [Entrance.template](../../../Rule30/PentaPostTemplate.lean) rules out every fixed finite spacetime test, observing sites `i-k..i` for `H+1` ticks, when `n > k+2H+1` and the test continuously accepts windows beginning at or after a fixed arming time no later than `D+H`.

The [imitation construction](../../../Rule30/PentaPostWindow.lean) starts at time `D+H`. Prescribe the full `k+2H+1` cells needed at that time to reproduce a desired movie. Each next cell from right to left has a fresh independent incoming bit with XOR coefficient one. This sets the entire base of the light cone. One unused input bit is set to one, so the tag machine runs forever. Every local movie that can occur on any orbit can appear on such an immortal input.

The last argument needs independently variable bits entering from the west. It does not apply to a restricted compiler alphabet or to the original Quick Stop and Rivet Free experiments, which carry their variable data on the east.

## Check the direction of the input

```sh
python -m research penta_post_rhythm
python -m unittest discover -s tests -p 'test_penta_post*.py'
```

The examples deliberately overwrite a small piece of the normally fixed western side of [Quick Stop](../../quick_stop/free/README.md) and [Rivet Free](../../compass_bell_seven_sound/rivet_free/README.md). On the checked reference segments, the site-three trace repeats every eleven ticks and the Rivet site-zero trace every 26 ticks. Rivet's marker spacing is thirteen. Inserting the two-bit word `11` causes a first column mismatch at ticks 65 and 64 respectively. Other immortal words copy the same four-cell movie `0000, 0001, 0011` onto the two backgrounds. The replay uses exact light cones. The compiled CM2 inputs above are far too large for this simulation.
