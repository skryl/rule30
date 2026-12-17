# A stationary read for whole three-letter table programs

The [ternary compiler](../synth/README.md) implements any map of
16 states using E, O and D. A state can pass through phase five in the
middle of a computation. The following detector reports exactly the
visits to phase five **at the inputs to whole tables**. It reads a
single column at site −884, sliding one ordinary tick at a time.

Each table occupies 867 symbols. Let s(n) be the phase just before table
n, starting with s(0) equal to the initial phase. Matches start at exactly

    23,072,604 n + 374,677   for all n with s(n) = 5.

This holds on one orbit for any stream of tables. For periodic table
sequences a common pair of periodic exteriors exists for all initial
phases. In particular, `Trio.Pilot.tag` applies this to the sixteen
words of the Apex tag dictionary for the appendants ε, ε, 011, where
phase five denotes the empty word.

## Relative probes

Require `0111001` at offsets 0 through 6 and a one at all 19 offsets
below. All 26 samples come from the same site.

    417 816 1207 1603 1997 2394 2787 3183
    3577 3973 4367 4762 5159 5552 5948
    159678 372574 532246 745142

The first 22 samples implement [the extended beacon](../../../Rule30/TagRelayApexBeaconLongRun.lean)
with 15 extra checks. The three fixed returns each provide the protected
prefix it needs. A candidate therefore begins 2,109 ticks into a
26,612-tick letter whose input was five. For each of the four later
samples the launch date is now known relative to the candidate. Each
asks whether the state is again five after 6, 14, 20 or 28 letters.

## Why intermediate visits are excluded

A six-letter return to five followed by an eight-letter return to five
is absent inside every cyclic rotation of the 21 data cards. This is
a small finite check on the doubled cards. A new 51-letter permutation
at the start of every table has precisely two such sequences, beginning
14 and 28 letters into that card. Its first 14 letters fix five and map
no other input to five. Composing the desired table with the inverse of
the full permutation compensates for this added card.

A match needs two consecutive 14-letter sequences of this kind. If the
first crosses a card seam, the second starts too early in the following
card. If the first starts at offset 28 of the new card, six more letters
from offset 42 fail the required return. This leaves exactly offset 14
of the new card. No command counter enters the observation.

## Replay and checks

```sh
lake build Rule30.TagRelayApexTrioPilotTag
python -m unittest discover -s tests -p test_tag_relay_apex_trio_pilot.py
make orbit_fast preload_fast
python -m research tag_relay_apex_trio_pilot 5 0
```

The two raw orbits use a common 43-letter western prefix and different
initial register shells. Each replay checks all complete windows in
1,143,433 consecutive readings. Phase five gives 1,959 seven-bit
candidates and one full match at 374,677. Phase zero gives 1,950
candidates and no full match. The continuation outside this prefix
cannot affect the sampled cones.

The Lean roots in `Rule30.TagRelay.Apex.Trio.Pilot` include
`signed`, `landed`, `alarm`, `encoding` and `tag`. These prove the
all-time claims. A general unbounded queue still needs a physical
connection to this finite controller.
