# B75 Pulse cannot wait indefinitely for its next packet

An exhaustive finite calculation gives a uniform bound on the
[ordinary B75 Pulse receiver](../../forward_loom/b75_pulse/README.md). For every
initial row satisfying `Pulse.Ready`, **every 579 consecutive rounds
contain at least one packet**. One round lasts eight ordinary ticks.
Consequently every interval of 4,632 consecutive ticks contains at
least one receipt. This covers arbitrary eastern continuations, even
nonperiodic ones.

This rules out using *every* packet as a visit marker for a stream
with unbounded gaps. It also rules out literal `Pulse.Serial` for
a cyclic tag run having 579 consecutive *live* zero commands,
even if the run eventually stops. It makes no claim that the fixed
compiled interpreter has such a run. A code using several packets
per event, a longer pattern or another receiver can evade this bound.
In particular it gives no bound on the gap between three-packet reports.

## Proof and verification status

The Lean kernel checks the reduction from Rule 30 to a **single
finite calculation**. Its last equality `trial = []` remains an
explicit hypothesis. Lean evaluation and a separate Python graph
calculation both returned the empty list or set. They are
computational evidence for that equality. No evaluation axiom is
used in the Lean proofs.

For each width n, read sites 1 through n as a little-endian integer x.
Site 0 supplies seven ones followed by one zero. Start with the nine
allowed five-bit values other than 19. For each of eight ticks k
enumerate both choices of an independent right exterior bit b. Send
x to the low n bits of

```text
(2·x + [k≠7]) xor (x or floor(x/2) or b·2^(n−1)).
```

This gives a directed graph on all currently eligible windows. Every
true silent sequence traces a path. Independent exterior choices
can add paths, so excluding every path also excludes every real one.

Remove all vertices with no incoming edge, then repeat until stable.
At each removal the walk obtained by discarding its first position
still survives. Likewise, remove all vertices with no outgoing edge
in layers. This time discard the last position at each layer.
Lift the remaining windows to width n+1 by adjoining either new bit,
and repeat. No alignment assumption passes between widths beyond
the central interval guaranteed by these two reductions.

| Width | Candidates | Left layers | Right layers | Survivors |
| --- | ---: | ---: | ---: | ---: |
| 5 | 9 | 1 | 0 | 6 |
| 30 | 4,222 | 8 | 6 | 2,575 |
| 37 | 1,872 | 31 | 5 | 566 |
| 55 | 106 | 6 | 5 | 18 |
| 56 | 36 | 9 | 0 | 0 |

Across 52 levels there are 62,303 candidate vertices and 226,618
induced edges. The left layers total 334 and the right layers 244.
A run of 579 silent rounds would therefore leave at least one
position at width 56, a contradiction. The bound need not be sharp.

## Reproduce

```sh
python3 -m research double_relay_bobbin_track_pulse_cut
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_cut.py
lake build Rule30.DoubleRelayBobbinTrackPulseCut
```

The Python command derives all removal counts. To evaluate the same
finite check independently in Lean, put the following in a temporary
file and run `lake env lean file.lean` after the build.

```lean
import Rule30.DoubleRelayBobbinTrackPulseCut
open Rule30.DoubleRelay.Bobbin.Track.PulseCut
#eval trial
```

The result is `[]`. The Lean calculation uses hash sets and the
fixed removal counts. Python recomputes the counts by updating
predecessor and successor sets. Its tests separately compare
one-round transitions with unpacked, bit-by-bit updates on all 256
eastern histories for selected widths.

* [Frame](../../../Rule30/DoubleRelayBobbinTrackPulseCutFrame.lean) verifies
  the packed ordinary step, the eight-tick edges and window growth.
* [Graph](../../../Rule30/DoubleRelayBobbinTrackPulseCutGraph.lean) proves
  that trimming any chosen numbers of layers preserves the interior
  of every real walk, independent of the numerical search.
* [PulseCut](../../../Rule30/DoubleRelayBobbinTrackPulseCut.lean) supplies
  `packets`, `receipts` and the `Serial` obstructions `impossible`
  and `zero_run`, all taking the finite equality explicitly.
