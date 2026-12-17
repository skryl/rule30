# A four-cell alarm and a permanent veto for every input

[Panel.certificate](../../../Rule30/CompassQueueFlarePanel.lean) proves a
continuous Rule 30 alarm for **every finite binary tape**, starting
in phase zero of the cyclic tag program `(1, 1, 01)`. Phase 1 with a
one head is marked. Watch for **1100 at sites 7 through 10** on
every tick from zero. A second alarm, **0011 at sites −2 through 1**,
follows the first by 16 ticks. Both remain absent on unmarked
computations, including the empty tape.

[Panel.edited](../../../Rule30/CompassQueueFlarePanelTrial.lean) makes a
one-cell comparison possible on every trial up to and including
the first mark. On a separate copy, invert site 10 immediately
before reading that row, then continue ordinary Rule 30.

| Source head | Sites 7 through 10 | Copy after the one-cell change |
|---|---|---|
| Zero or exhausted | 1101 | First 1100 now, first 0011 after 16 ticks |
| One | 1100 | Neither alarm ever fires |

Site 10 is zero one tick before every such trial. In the unaltered
run a miss keeps both alarms absent through that trial's deadline.
The simulation clock for source command j is

```
286 floor(j/3) + 24 (j mod 3).
```

The head is tested for comparison at `24+286k` for command
`3k+1`. The detector itself takes no timing input. The full source
configuration is unique on each live comparison row. Proving this
uses information from the whole row, including the distant record.

## Physical layout

The patch uses the [Ribbon](../../compass_bell/crest_ribbon/README.md) input
transformation. In one pass copy phase-one input bits. In a second
pass encode the potential first-generation appendants from phases
zero and two, with the same length-dependent edge adjustment as
Ribbon. No first mark, source orbit or chosen report date is supplied.
For the resulting sequence of pairs (b, c), period k starts at
`A(k) = 9+143k`. Replace six cells in the period according to this
table, with offsets measured east from A(k).

| k | +12 | +13 | +14 | +15 | +16 | +17 |
|---|---|---|---|---|---|---|
| Even | b | c | 1 | 1 | 1 | c |
| Odd | b | c | c | c | complement of b | c |

In particular, the two original operands stay at +12 and +13.
The extra sites copy individual operands. The normal pair (0, 1)
leaves the whole period intact. The left period is 143. The patch
starts at site 9 and has length `4647+1606m` for m input bits.
The cap, input record, isolated marker and zero right tail are the
same as in Ribbon.

[PanelCell](../../../Rule30/CompassQueueFlarePanelCell.lean) checks all
eight combinations of period parity and operand values. The first
nonstandard pair emits a ten-bit word after 22 ticks. Its integer
value, low site first, is 320 for even periods and 800 or 544 for
odd periods. A passage over 13 sites takes 26 ticks. The transient
544 joins the propagation from 800 after five ticks. The other two
profiles alternate on every passage. Exactly 11k passages bring
all cases to profile 320 at site 9. Two ticks later the signal
controls site 10.

The [Cut](../flare_cut/README.md) proof now applies. A successful
veto enters the stationary shield in seven ticks, for every higher
continuation of that incoming profile. A changed miss sends a wave
that reaches the downstream alarm in 16 ticks. The two alarms are
proved absent up to each live trial.

## Source checks and limits

[Panel.accounting](../../../Rule30/CompassQueueFlarePanel.lean) proves at
every command j that the remaining tape is the initial tape followed
by the actual writes so far, with j symbols dropped. This includes
exhaustion. `Panel.symbols` links the value of site 10 to the original
or written symbol accordingly. On input `10`, the first command
appends a one, that generated one appends `01`, and command 4 reads
the generated grandchild. [PanelRange](../../../Rule30/CompassQueueFlarePanelRange.lean)
proves that example and, for each n ≥ 1, n+1 different generated
first reports at length 3n+1 plus a productive unmarked run.

| Tape | First marked command | First 1100 | First 0011 |
|---|---:|---:|---:|
| empty | none | never | never |
| `0101` | 1 | 24 | 40 |
| `0011` | none | never | never |
| `10` | 4 | 310 | 326 |
| `0011011011010` | 25 | 2312 | 2328 |
| `0011011011011` | none | never | never |

This table has finite-state behavior up to the first mark. The
encoder exploits its particular appendants. The result gives no
general reduction for arbitrary cyclic tag programs or universal
receiver for late moving Queue taps.

## Replay

```sh
lake build Rule30.CompassQueueFlarePanelRange
python -m research compass_queue_flare_panel 10 --diagnostic
python -m research compass_queue_flare_panel --all 8 --diagnostic
python -m unittest discover -s tests -p test_compass_queue_flare_panel.py
```

The script scans both stationary alarms on every tick before
comparing with a direct source run. Diagnostics repeat the experiment
from the original row for each individual edit. A finite search checks
closure of the observed post-veto shield under both higher extensions.
Lean proves the infinite claims.
