# One stationary command pin for each genuine visit

Both [Escort](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md) probes start at
site 408 on the first tick. At every joint visit, including the first,
a single raw high ends the run. A low launches a clock probe and
a data probe. The **entire current instruction is visible at that
same physical site** during a fixed interval. Each required sample
also occurs in a bounded spatial window of the launch row itself.

Only the clock probe now needs to look for a turn while moving. The
data probe stays put for the fixed interval, then follows one straight
progression without reading any further cells. Their unique meeting
restores the full invariant, including the correct instruction and
the new argument. The stop bit and all later commands use the
ordinary residue table. No duplicate labels or separate stop field
are needed.

**The probes are still external.** The first low in the clock scan
is a physical event. The later meeting with the data path has no
known marker internal to Rule 30. In fact every sufficiently large
alternative argument has its own intact row and command along the
clock's return. Reading high cells without the meeting condition
does not give an intrinsic halt detector.

## One launch

Write i = d q + r for the current argument. Frame r of a periodic
[bank](TWIN_GATED_BUNDLE_CHAIN_BALANCED.md) supplies its instruction.
The front holds i itself. The low-level reference has moved 8702
places east of the meeting, putting the pin directly over the
first opcode record.

Let W = 113000 G. The data probe can read three fields in order
within W ticks at the very same site. At each indicated distance D,
take the first sample of the corresponding rank condition.

| Field | Distance D at rank j starting from zero | Stop scanning at |
| --- | --- | --- |
| Opcode | 21796 j | first high, rank a + 1 |
| Weight | 45279 G + 1687 j | first low, rank z = 1 + a r |
| Payment | 90558 G + 21796 j | first high, rank w = 1 + d (b − 1) |

An opcode high at rank zero, on the **launch tick**, means halt.
Otherwise the finite fields give the multiplier a, the current
residue r = (z − 1) / a and the constant b = 1 + (w − 1) / d.
Only G and d are installation constants for this decoding.

The exact relative sampling time is D + h − 3, where h is selected
by D modulo 15 from this list in order.

```text
3 17 31 15 14 28 57 56 130 54 23 7 6 65 19
```

Every such delay is a multiple of 15. The difference between one
extra selector and a bridge is a literal high versus low at index h.
While i ≥ W, pulses keep the western records intact in moving
coordinates. Thus the sample at delay t also equals the site t places
west in the launch row. The finite list works for the entire unbounded
run, including commands read after arbitrarily many meetings.

## Motion and contact

Use (elapsed ticks, ray displacement). The physical displacement is
ticks minus rays. For a pair (j, m) set

```text
R       = (d − 1) j + m
P       = (8229 G − 1) R + j − m
H(j, m) = (15 P, 181116 G R)
```

* Clock reads H(k, 0) with 8702 subtracted from the ray displacement,
  for k = 1, 2, … . Its first low occurs at k = i. After turning it
  visits H(i, m) for m = 1, 2, … . This includes the compensating
  shift in the first return stride.
* After the stationary window, Data goes to H(r, b). Each successive
  stride adds H(d, a). At stride count u starting at zero it is
  therefore at H(r + d u, b + a u).

These paths use only causal jumps. Even the first data jump after
waiting W ticks fits the light cone because b ≥ 3. The map H is
injective. Thus contact occurs only at u = q and m = a q + b,
which is exactly the next argument n. The front at H(i, m) is m
and the bank phase is m modulo d. This proves both the restored
invariant at the real meeting and the availability of other candidate
rows when Data is ignored.

## Fixed interpreter

Two prelude instructions enter the 719-label interpreter. Start the
two counters at (x + 1, 1), where x is the encoded instance. The
prelude decrements each once, then enters the usual program.
This makes the initial residue zero for every input, so the same
site and period phase serve all inputs. The growing factor starts
at 6 (W + 13) + 1 to keep the observation window available.
The resulting constants are d = 4326 and G = 1197713666. The west
period has 938418018641013456 cells. The east is eventually zero.

The Lean namespace `Escort.Launch` includes `lookup`, `decoded`,
`contact`, `clockPath`, `position`, `safe`, `equivalent`, `outside`,
`correct`, `stationary`, `rival`, `history`, `unique`, `continues`,
`detector` and `available`. The detector equivalence quantifies
over all programs and inputs of the two-counter source, with the
two external paths as part of the observation rule.

## Independent checks

The small native check takes **only the stationary command windows**
on the two-sided periodic extension of the western bank. It checks
each of two and three frame positions by ordinary forward Rule 30.
It does not replay a full-size loaded interpreter. The path tests
give synthetic turn samples to separate generators and check their
co-location against direct arithmetic.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchSnapshot
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_launch.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch
```
