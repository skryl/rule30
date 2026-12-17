# A real Queue tap drives a three-state switch

The [coupled row](../flare_couple/README.md) carried the Queue and
an independent register. Here a moving Queue cell supplies the
initial register state. A separate diagnostic changes just this one
cell on the sampling row. Both physical outcomes then run under the
same lower controller.

## Fifteen ordinary ticks

Let a be the register's entry site. On the period-143 background
at phase 124−39·15 at a, write the integer 202 at a+6 through a+14,
low site first. Leave all sites from a+15 on unrestricted. At tick 15
the ten cells beginning at a have switched according to the original
cell at a+15.

| Sample | State | Allowed packed words |
| --- | --- | --- |
| 0 | second | 609 |
| 1 | first | 49 or 817 |

`Probe.sample` checks both backward paths, 0xcf and 0x393, at width
ten. The lower cut stays clear before arrival, so the same inverse
controller can operate on either result. `ProbePlan.sampled` reads
the bit at a+4 after 15 ticks on the actual alarm orbit.
`ProbePlan.current` locates the moving two-cell register indicators
after each subsequent prefix of data commands.

To choose a later sample time T and a Queue address j, the encoder
places tap j+1 at a+15−T and retains the whole ray above it. It
prepares the lower controller by inverse evolution. `Probe.dummy`
allows any dummy upper continuation in the destination of that
inverse calculation. The installed lower cells can still depend on
the earlier Queue orbit. At tick T, `ProbePlan.flip` proves equality
of the two **entire rows** after flipping just cell a+15 when their
initial launch ages differ by 2^(j+1).

## All initial tapes of the growing program

Use `Growth.Terminal.code` with the [four-phase program](../flare_growth_switch/README.md).
On an input u followed by b, the Queue consumes u and appends its
productions. The contact is the actual next launch with head b.
The calculated contact time T uses only u and the remaining length
one. `Terminal.endpoint` proves its full tape, parse and physical tap.
`Terminal.moving` covers every nonempty Queue step.

The switch program is identical for both choices of b. It uses the
commands for u followed by a **zero**. The head b enters through
the live tap and, after polarity correction, selects the reporting
state if b is one and the final original index is outside phase 2.
At phase 2 the head is irrelevant. The register retains a reporting
state through every later command.

`Terminal.detected` and `observer` equate the fixed every-tick alarm,
the marked source predicate and the moving raw reports. Empty and
unmarked tapes never fire. If M is the length-only gap from the
coupled row and n is the nonzero input length, the first positive
0011 at sites −2 through 1 occurs at

    T + 31 + 21736(1 + T + M + n).

The other initial bits enter through the compiled commands. The
timing still selects a particular head. This is one physical Queue
input to a finite register. It does not extract every future mark
of a general program.

`Terminal.family` uses 4k+3 zeros followed by zero. At the launch
after those 4k+3 genuine commands, flipping just the probed cell
changes permanent silence to a first stationary hit for every k.
`Terminal.exchange` identifies this altered row with the corresponding
positive run at exactly that tick.

## Replay

Run `python -m research compass_queue_flare_probe ssss --suffix 1111111111111`.
The two sample rows differ only at site 10891. The one reports at
21767 and the zero stays silent. The replay checks a finite cone
beginning at the sample. Lean treats all upper continuations,
earlier Queue evolution and all-time rejection.

The Lean modules are `CompassQueueFlareProbe` with extensions
`Start`, `Result`, `Clock`, `Age`, `Test`, `Code` and `Observe`,
then `CompassQueueFlareGrowthTerminal`, `Result` and `Live`.
