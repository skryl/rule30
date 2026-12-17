# A fixed halt word in the moving head sequence

For every cyclic tag program and finite input, the mounted Rule 30 orbit
admits a single sequence of physical head reads in which

```text
1 00000000000 1
```

occurs once if the source halts, and never otherwise. This works from
the first loader command, including empty input. There is no choice of
horizon, decoder phase or arming threshold in the word. Two high reads
twelve commands apart suffice. The eleven intermediate reads must be low.

**These are consecutive visited heads, not adjacent cells or ordinary
ticks.** The reader still follows moving rows and computes unbounded
durations. Arbitrarily long false approaches exist on the same orbit
if that chain is not rooted at the genuine start. This leaves the local
halt problem open.

## How the marker survives

Prepend a one and follow every source bit with a one. The table alternates
empty rules with the original rules, each appendant now carrying a one
after every bit. At the start of a source step the tape is

```text
1 b₀ 1 b₁ 1 … bₙ 1
```

The first one uses a neutral rule. The following data bit performs the
original transition. If the original tape was empty, dropping the single
marker leaves an empty tape. This ensures a real marker even on initially
empty input. Apply the [zero guard](../sentinel/README.md) and use the
high [generated fork](../fork/README.md) branch. One source step now
uses 48 compiled commands. A marker one occupies the twelfth offset in
its 24-command guarded block. An empty next block reads high at offset
zero. Otherwise its literal zero guard reads low.

Before the first block all highs lie in residues 0 through 11 modulo 24.
During active blocks only offset 12 can be high. A high at offset zero
marks the terminal empty tape. The proof checks the two loading batches
and the transition between loading and execution. It establishes that
there is no other pair of highs twelve commands apart.

## A literal head on every visit

Let `c` be the installed binary clock, `P` its strobe length, and
`D₀ = 0`. For each rank k, read tap k + 1 at strobe `Dₖ + 2^k`.
Set `Dₖ₊₁ = Dₖ` on high, or `Dₖ₊₁ = Dₖ + 2^(k+1)` on low.
All ranks use the same recurrence. It refers only to the physical clock.

For a compiled tape v the new strobe is

```text
N(k,v) = Dₖ₊₁ + 2^k (2 body(v) + 5)
```

Tap k + 1 flips every `2^(k+1)` strobes. At `N(k,v)` this gives the literal
first bit of v, with empty mapped to one. Every appointment is strictly
later than the clock reading that determines its next delay. The bias
increments are zero or a single dyadic power. Earlier low digits never
change, so the finite moving comparisons still identify the exact
command and tape. The unique duration is the original binary cost plus
`Dₖ₊₂ − Dₖ₊₁`. The head bit in the cost is the actual cell value.

At strobe u the ordinary tick is `t = P·u`. The physical head cell is
at `tap(k+1) − station + t`. A read-only rank check on a moving band
identifies the tap without testing a candidate tape. The successor move
still requires the longer parse. The start is `D₁ + E`, where E is the
compiled initial age. All cells are on the same mounted Rule 30 orbit.
The counterfactual single-cell flip in `veto` preserves the rank, reverses
the signal and excludes every parse with the old head. It is absent from
the actual execution.

## Why the start matters

On the very same installed orbit one can choose a sufficiently large
multiple of the table size as a new starting rank. The moving rows then
support the complete execution of **any other input** to the same program,
with shifted ranks and new physical durations. The copied rows give the
entire alternative parsed tapes and the correct literal heads. Every
active row has its unique positive outgoing duration.

In particular, for any prescribed delay and any number of incoming
moves, a false chain can start later than that delay, pass at least that
many checks, give the full 13-read word and end with no possible outgoing
move. None of its incoming contacts can be reached from the true start.
The theorem `control` gives this on the nonhalting one-rule program
`1` with input `1`. Thus checking a longer finite approach to the
word does not authenticate it. An independent intrinsic synchronization
mechanism is still required.

## Verification

The nineteen modules share the prefix `Rule30.CopperGuardBeacon`.

| Module suffixes | Result |
| --- | --- |
| base, Parse, Move, Visit | Unbounded compatible timings, full physical parses and unique transitions |
| Guard, Boot, Signal | The guarded phase test works throughout the loader |
| Support, Slots, Pair | Two highs twelve visits apart imply the unique terminal event |
| Marker, Result | The marker compiler supplies this event on every source halt |
| Rank, Reader | `exactDetector` follows physical edges and tests the fixed word |
| Edit | `veto` checks the one-cell diagnostic |
| Copy, Replay, False, Mirage | `late` and `control` prove arbitrary false approaches |

```sh
lake build Rule30.CopperGuardBeaconEdit Rule30.CopperGuardBeaconMirage
python3 -m research copper_guard_beacon
python3 -m unittest discover -s tests -p test_copper_guard_beacon.py
```

The finite compiled replay checks 2,703,624 head values for 840 small
program and input pairs through six source steps. It sees 476 first
stops. The infinite statements are Lean theorems.

The direct replay uses a smaller **unmounted** example. A single
isolated one at site zero supplies header `00001`, with period eight
in the moving frame. Only rule 1 of five has a nonempty appendant,
`00001`. The finite replay checks 65,536 strobes, or 524,288 Rule 30
ticks, and decodes the recorded heads and tapes from physical bands.
The native light-cone runner independently checks 54 windows when
`orbit_fast` is built.

| Initial tape | First strobe | Observed heads |
| --- | ---: | --- |
| `1` then eleven zeros | 8,197 | `1000000000001` |
| Twelve zeros | 8,195 | `0000000000001` |
| `01` | 15 | `010000100001` |

These three small tests share one physical film and use different
initial appointments. The first two chains meet at strobe 8,198
and both reach empty at 22,792. The third regenerates its source
state every five commands. The first chain's apparent marker at 8,197
falls inside the third chain's wait from 584 to 12,936. These direct
tests illustrate the timing and the need for authentication. They
do not simulate the much longer mounted construction.
