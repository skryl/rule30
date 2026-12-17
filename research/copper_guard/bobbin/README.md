# A fixed Bobbin alarm after two generations of writes

The five appendants of [Bobbin](../../forward_loom_bobbin/overview/README.md) drive a
single Rule 30 orbit. For every width m a common layout accepts all
2^m independent choices between groups of five X or five Y records.
The same stationary 01 at sites 0 and 1 occurs iff the actual queue
empties. Every supplied record and every generated daughter has
already been read and rewritten before the receiver contact.

This proves a restricted all-zero test. The hardware reserves one
contact per input width. The detector inspects every tick and uses
no launch counter. The missing step for arbitrary computation is a
receiver that works when the critical launch cannot be scheduled.

## Source and time

Use the unmodified table `10000, 00100, 01000, 0, 00110`. Set
`X=01000` and `Y=00100`. For a bit string w of length m, write
`group(0)=X^5` and `group(1)=Y^5`. Powers mean repetition.
The compiler chooses h and a with `0 ≤ a < h` from m alone.

```text
front = m + 1 + a
tail  = h − a + 4m + 2
tape  = X^(5 front) group(w[0]) ... group(w[m−1]) X^(5 tail) X³ 0
N     = 5(h + 6m + 3) + 3
K     = 10N + 1
```

The N records first swap X and Y. The trailing zero changes the
phase of the next sweep. Each daughter of X then appends a single
zero and each daughter of Y appends X. The second sweep ends at
command K. The new tape has length `N + 20 count₁(w)`. In the
[one-position representation](../../forward_loom_bobbin/fifo/README.md), the
write phase is 4 and there are five 2s per set bit. A nonempty
such queue survives forever. An empty list of ones leaves exactly
N physical zeros to consume.

| Event | All X | At least one Y |
| --- | --- | --- |
| All supplied groups rewritten twice | Before contact T | Before contact T |
| Command K | At or before T | After the comparison alarm date |
| Command K head | 0 | 0 |
| Station contact | Low, before command K+2 | High |
| First empty tape | Command K+N, after T | Never |
| Stationary report | Strictly after exhaustion | Never |

Both K heads have the same physical trace when aligned by launch.
Their **arrival times** differ. A launch-cell flip on the draining
run changes the cell at contact. A flip of that contact cell cancels
the eventual alarm or provokes one on a live run. These are separate
diagnostic interventions. The original trajectories are autonomous,
and the western half-line through site zero is identical for every
payload of the same length up to and including the comparison date.

## Choosing the clock without seeing the payload

Use the [moving rail](../thread/README.md) with a 21-cell raw
header, base period `2^15` and odd multiplier p congruent to 1
modulo 4. Let E be the initial binary age of the all-X tape,
and A the age of N zeros at K. With `Q=2^25` any initial age is
`E + Q^front i`, where `0 ≤ i ≤ 2^(25m+2)`. The increment vanishes
exactly on the draining input. The contact time is
`T = 2^15 p (A − E + t)`, with `0 ≤ t < 2^(K+2)`.

The bare tap at rank K+1 changes sign after a half-period. Apply
the [digit-restricted progression theorem](../../../Rule30/CompassQueueMaskLine.lean)
to this coloring sampled at multiples of `Q^(m+1)`. A monochromatic
progression can be moved backwards until it has a predecessor of
opposite color. Its step has only binary digits in radix Q, so it
factors as `Q^a p`, with the lowest nonzero place a and `p ≡ 1 mod 4`.
Odd multiplication is invertible modulo the full period, providing
the offset t. This makes the contact low for zero increment and
high for **every** positive increment in the interval. The total
search in Lean tests only the bare clock and numeric offsets. It is
a proof of effectiveness with extremely large costs.

## Checks

The Lean namespace is `Rule30.Copper.GuardBobbin`. Theorems
`payload`, `renewed`, `aligned`, `retained`, `veto` and `ignite`
cover the two writes, timing, launch trace and causal diagnostics.
`simulation` and `begins` give the actual simulation invariant,
including exact moving parses up to the empty tape or forever.
`result` combines timing and the local detector. `broken` gives
the equivalent single-site heartbeat test.

```sh
lake build Rule30.CopperGuardBobbinResult
python3 -m unittest discover -s tests -p 'test_copper_guard_bobbin.py'
```

Python checks 124 finite source runs through K+N for widths zero
through four, with four padding choices. It tests retiming on a
synthetic square wave. The physical Rule 30 and infinite-time
statements depend on the Lean proofs.
