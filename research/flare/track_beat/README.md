# An early halt signal in the eight-rule machine

For any fixed [two-counter compiler](../../double_relay_bobbin_track/overview/README.md)
program there is a fixed lag between two phase samples that detects
halting on every input. On a halting computation, the second sample
can still be taken with data in the machine. There is no time bound.

This is a signal **in the compressed machine**. Reading a phase bit
once per pair of queue generations still requires an observer to find
those boundaries. In particular the lag below counts sweeps, not
ordinary Rule 30 ticks at a fixed site.

## Detector

Let `h` be the bit length of `3m + 2`, where `m` is the controller
alphabet size. For the small two-counter controller `m = 312n` for
`n` program labels. Emit one initial 1. Then sample the phase half
`p` at the **start** of each compressed sweep. A sweep takes two
queue generations. Check whether two ones occur exactly `h + 2`
positions apart. No intervening samples need to be inspected.

For one program label, `h = 10`. The three possible gaps between
successive highs up through the first halt pass are 14, 15 and 12.
Only 12 signals halt. The initial 1 lets the same test work if the
first controller pass halts.

## Why this works

At the beginning of a controller pass, `p = 0` and the binary data
length has the form `2^k (4j + 1)`. The first `k` sweeps halve
even lengths. The next takes even-indexed positions of the odd length
`4j + 1` and toggles `p` to 1, with `2j + 1` letters still present.
The sweep starting at that high resets `p` to zero. On a live pass
it also reconstructs the next represented controller word.

| Pass | k | Low samples | Gap to next high |
| --- | --- | --- | --- |
| Local, prefix, or absent broadcast | h + 2 | h + 3 | h + 4 |
| Present broadcast | h + 3 | h + 4 | h + 5 |
| Halt | h | h + 1 | h + 2 |

The two live gaps both exceed the tested lag. A hit on an infinite
live computation is impossible. A first halt pass guarantees a hit
without inspecting the subsequent drain.

## Lean

All three files use namespace `Rule30.DoubleRelay.Bobbin.Track.Beat`.

* [simulate and oneNonempty](../../../Rule30/FlareTrackBeat.lean) establish
  the pass-dependent exponent and the nonempty high.
* [delay and onward](../../../Rule30/FlareTrackBeatSignal.lean) splice the
  next pass onto the current high.
* [counter and signalTime](../../../Rule30/FlareTrackBeatCounter.lean) prove
  equivalence with two-counter halting and with exhaustion of the
  compiled cyclic tag program, respectively. The latter theorem
  requires the second high to occur on nonempty data.
