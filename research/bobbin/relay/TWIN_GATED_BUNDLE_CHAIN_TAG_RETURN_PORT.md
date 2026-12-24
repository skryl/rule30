# Reopening the same stock after the second append

The [two-step construction](TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN.md)
produces a new head and then a new tape. A later translated view on
the **same Rule 30 orbit** admits another weighted dividend, with its
rear reset to zero and the entire programmed western stock restored
to its entry phase. The proof includes the actual eight-rule source.

No cells are replaced. Two marker indices specify when and where
to look next. These observations select a frame. They are external
timing operations and do not change the Rule 30 evolution.

## What the two markers carry

Use D = 2m for m rules, M = 2D and slot size G. Suppose the first
step leaves a nonempty tape c · v. The unique first low in the
slot test is at k. The first low in its output word is at a.

* k mod M recovers c and the phase r of the first output.
* a is the complete tape code after the second append.
* The next slot digit s is m c + r, obtained from k mod M alone.

The new address must therefore be Da + s. Its weighted dividend
is G(Da + s) + a. The crucial issue is obtaining that dividend at
a new entry point that also has the right program and rear state.

## The return frame

Measure from the beginning of the periodic run, after the initial
bias. The following formulas use only the two marker indices and
fixed program parameters.

```text
N = M (k + a + 6)
H = G (k + M (k + 5) + M − s) + (GD − 1) a + floor(k/D)
time = 30,840 G N + 15 H
rays = 45,279 G N
```

At N completed slots the rear is zero and the western stock has
exactly its original phase. The front holds the initial weighted
dividend plus GN. The additional H pulses leave that rear and
program in place. The front balance is

```text
Gk + floor(k/D) + GN − H = G(Da + s) + a.
```

The translated row at site z is the actual cell at time `time`,
site `z + time − rays`. The theorem proves equality of whole rows,
including both infinite exteriors. It also proves that the slot
marker, word marker and next origin lie in strict forward order
inside successive Rule 30 light cones.

## Scope of reuse

`Return.fixedReturn` gives the new entry point and the next slot
trigger whenever a second head exists, including when the length
changes. The new trigger already reads the next head and residue
if the second output is nonempty.

The **payment bank** still encodes the original tail length L. It
applies again when length(v) = L, as shown by `Return.reuse`. When
that equality fails, correct alignment of the next append is open.
The timing view also needs the two marker indices. This result does
not establish a physical halt pattern for a complete tag computation.

## Verification

```sh
make orbit_fast
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_port
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnIncoming
```

The separate native test begins at the register interface. It uses
front ten and rear zero, corresponding to the first output for a
one-rule system with empty appendant and initial tape `00`. It
directly supplies that incoming register to keep the replay small.
The first bank has its own independent physical test.

The AVX-512 run used an 11,779-cell data patch and a 362,232-cell
west period. The initial gate track read `11110`, the output line
read `10` and an independent rear lag check read `001`. The new
origin was at tick 2,715,315 with a displacement of 3,984,552 rays.
On the same propagation the new slot track read `110`. Its low at
tick 2,838,810 and site −1,326,450 agrees with address two and the
second tape being empty.
