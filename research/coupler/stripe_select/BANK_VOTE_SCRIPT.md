# A finite command list orders pairs of physical writes

For **any finite binary word**, one initial Rule 30 row makes
the following sequence of choices. Each instruction has a shallow
slot and a deeper slot, the same two slots for either bit.

| Bit | First scan | Second scan |
| --- | --- | --- |
| 0 | Write the shallow slot | Write the deeper slot |
| 1 | Write the deeper slot | Write the shallow slot |

Both scans complement their data and launch a chain of controlled
XORs. At one shared marker coordinate the bit seen on the first
launch is the complement of the command and on the second it is
the command. The neighboring cell flips on exactly one of those
two first ticks. Every subsequent instruction uses deeper markers.

After the finite list the same comparison procedure can continue
forever at unbounded depths. **Changing one initial bit** instead
makes it report at a chosen later gap. The previous instruction
order and dates are identical. The values at more distant cells
need not agree.

[Main theorem](../../../Rule30/CouplerStripeRiseScriptResult.lean) ·
[Two writes](../../../Rule30/CouplerStripeRiseScriptSwap.lean) ·
[Replay](coupler_stripe_rise_script.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_script.py)

## What the result means

There are two distinct operations here. The automaton executes
all the scans, writes and transfers on its own. An external
observer chooses which two clocks to compare next from the
preceding verdict. It never modifies the automaton. It uses
one probe at a time, moving heads of speed at most two, a finite
number of timing states and unbounded distances between heads.

The input encodes the desired order in a phase of one existing
trajectory. The terminal edit encodes a cutoff. This demonstrates
programmable order with physical writes and an exact end signal.
It does **not** show that computed answers generate an arbitrary
subsequent program or determine when it terminates.

## The clock and the probes

Count clocks in units of T = 131,072 ticks. Depth d denotes site
t − d at tick t. Begin at clock s = 1. A beat lasts L = 2ᵐ
clocks in round m, starting at m = 0.

Use the [two-probe comparison](BANK_VOTE_PAIR.md). Leave a mark
at the first miss of the first probe. The second goes only to
that mark. An earlier miss, or the two raw cells and one saved
orientation there, determine which marker is deeper. A tie is
terminal. For this encoding use a fixed number of beats.

1. The first probe starts at s and the second at s + 19L.
2. If the first went deeper, wait 19 beats after the second launch.
   If the second went deeper, wait 20.
3. Double the beat by the [reflector procedure](../../../Rule30/CouplerStripeRisePairMotion.lean)
   in two more old beats. Launch the next round immediately.

Thus the next launch is s + 40L or s + 41L respectively. Each
instruction uses three rounds. Its first verdict gives the bit,
its second repeats the bit and its third always favors the second
probe. Once the digits run out the comparison keeps the second
probe until a possible tie. The observer receives no word length.

At the first clock of each round the marker lies at most two
ranks above m in the seed's sequence, or closer in a terminal
round. The [time bound](../../../Rule30/CouplerStripeRiseScriptTiming.lean)
gives k + 11 ≤ 4LT for a flight of k ticks. Each probe is back in
3k ticks, well before the next launch. Both writes of an
instruction and their first XORs also complete in the stated
order. The clock numbers and rank tests in the proof certify
the observations. They are unnecessary as inputs to the heads.

## Why the encoding works

For bits b₀, b₁, ... in execution order, set

```text
E = 3b₀ + 3b₁·8 + 3b₂·8² + ...
a = 40 + E.
```

Advance the original seed `0xde2d3d3b` by aT ticks and express
the resulting row relative to the moving origin. This is a
finite initial patch with two zero backgrounds. Computing the
phase this way can be expensive. The terminal variant below
needs only a finite eastern strip.

The invariant at the start of a round is

```text
a + s = L (41 + N).
```

Initially N = E. An odd clock multiple of L on the original
seed has marker depth Dₘ. For the first round of a command,
N is either 0 or 3 modulo 8. Divide both shifted clocks by L.

| Bit | First quotient mod 8 | Second quotient mod 8 | Marker depths |
| --- | --- | --- | --- |
| 0 | 1 | 4 | Dₘ then Dₘ₊₂ |
| 1 | 4 | 7 | Dₘ₊₂ then Dₘ |

The two depths differ by at least three because
[two successive one-cell advances are impossible](BANK_VOTE_LIMIT.md).
In particular, they use distinct data slots. The
[marker bit controls a real write](../../../Rule30/CouplerStripeRiseScriptGate.lean)
at depth Dₘ + 1. The launch with the shallower marker
has that bit high. The one with the deeper marker has it low.
On either launch the other controlling bit is zero.

An odd N makes the first probe deeper, so the restart adds
40L. An even N adds 41L. In both cases doubling L leaves
⌊N/2⌋ in the [same invariant](../../../Rule30/CouplerStripeRiseScriptCode.lean).
Each [block of three rounds](../../../Rule30/CouplerStripeRiseScriptBlock.lean)
therefore removes one octal digit. The two extra comparisons
ensure the probes always finish in time.

## A literal end signal

For a word of length n and any requested extra delay r in rounds,
choose h = 3n + r or h = 3n + r + 1 so there is a missing depth
d between Dₕ and Dₕ₊₁. One of these choices always works.
Complement the single initial cell at −d in the advanced row.

The [first-difference law](../../../Rule30/CouplerStripeRiseScriptPrefix.lean)
preserves all required marker locations through rank h and clips
deeper ones at d. The same conclusions hold if every initial cell
farther west is discarded, or if any other finite continuation is
used there. The command order and all previously selected launch
dates survive. In [round h + 1](../../../Rule30/CouplerStripeRiseScriptEnd.lean)
both probes now reach d. The observer reports exactly in this
round. On the unedited phase the comparisons continue indefinitely
and there is no tie.

## Replaying the clocks

The [native suffix sampler](../../general/orbits/README.md) retains
the exact strip from depth 160 through eastern coordinate 31.
It rebases the strip at each second launch. No discarded cell can
influence a later sample. The replay reads the raw pairs, checks
the writes and the first handoffs, and chooses the next launch
from the verdict. The requested word is used to prepare the
input and to check the resulting trace.

The AVX-512 replay of all four two-command lists used the same
terminal edit at depth 31. These are the command slots only.
The table omits the two extra comparisons after each command.
The last column includes the final probe's return to the origin.

| Word | First pair | Second pair | Tie reply tick |
| --- | --- | --- | --- |
| 00 | 17 → 21 | 23 → 31 | 1,001,390,128 |
| 01 | 17 → 21 | 31 → 23 | 998,244,400 |
| 10 | 21 → 17 | 23 → 31 | 1,000,996,912 |
| 11 | 21 → 17 | 31 → 23 | 997,851,184 |

```sh
lake build Rule30.CouplerStripeRiseScriptResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_script --bits 2
python3 -m research.coupler.stripe_select.coupler_stripe_rise_script --mode continue
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_script
```
