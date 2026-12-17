# Sending a terminal bit beside an arbitrary generated tape

A single stationary detector can share one orbit with an arbitrarily
large set of independently specified **raw data cells** in a newly
written queue. At a common tick T for a given width n, all n requested
values occupy the same n sites across every assignment. One more
generated cell switches between a delayed alarm and silence forever.

This is a scheduled contact in a decidable source family. The data
are inert in the drain, and the separate terminal bit is specified
by the input. The construction does not recognize a general queue's
unknown last step.

## The write and the drain

Use cyclic appendants `(0, 1, ε, 0001)`. Let w have n bits and
let b be a separate terminal bit. The desired generated tape has
one block `00x0` for each x in w followed by `000b`. Its length
is L = 4n + 4.

Each symbol z of this tape is produced by four initial commands
`(1−z) z f 0`. The first two commands together write precisely z.
The third appendant is empty, so two of these f slots can adjust
the elapsed cost without changing the writes. All other f are zero.

At command K = 4L exactly L nonempty writes have replaced all initial
symbols. Each generated data block is then consumed without producing
more symbols. At command R = K + L, b = 0 leads to an empty tape.
For b = 1 the final block has reproduced itself and will keep doing so.

## Moving the contact to the last symbol

The [tap constraint](../wire/README.md) suggests placing a transmitter
at the **last** generated symbol, leaving all earlier data to its east.
In the moving frame the reference clock has phase-zero Canal through
−1 and `010001` at sites 0 through 5, followed by blanks. A reference
unit is 32 ticks. The rank of data cell i is K + 4i + 3, starting with
i = 0. The terminal rank is R.

At T the physical terminal is at site `41(T + 1) + 31`. Just west of it,
the transmitter has a phase-four Canal half-line and the 30 bits of
`0x1810d0c7`, least significant bit first. East of the terminal, the
entire original generated reference strip survives. A sequential choice
of w cancels each data cell's reference polarity using only the earlier
symbols. This realizes every requested physical n-bit assignment, on
both branches, at the same sites. The terminal has a separate common
polarity adjustment for each w.

The fixed marker is spatial `01` at sites 0 and 1. It listens from
tick zero. When b = 0 it occurs for the first time at
`T + 72 + 129(T + 1)`, after actual queue exhaustion by tick 5T.
For b = 1 it never occurs. A detector comparing column zero to itself
13 ticks earlier has exactly the same eventual answer.

**Diagnostic only.** At T the two entire rows for fixed w and opposite
b differ at exactly the terminal site. Flipping that one cell on the
active branch therefore makes all later observations quiet. Even if
the original Binary clock is retained, the modified row fails every
parse with the original prefix through the original terminal bit.
The ordinary simulations contain no intervention.

## Cost and scope

Let B be the Binary age of the generated tape at command K minus
the initial age. Both terminal choices use one shared selection of
the inert f slots so that B is odd and not divisible by 13. Form S
by multiplying the B values for every w of width n and both terminal
bits. All runs of this width use T = 32S. Each individual clock uses
stride `32(S/B)`, an input-dependent factor that preserves the
positions of all data taps. The clock origin and finite patch contents
are input-dependent too. The patch bounds depend only on n. Both
periodic backgrounds and the marker are fixed for all inputs.

Even for n = 0 the contact is at tick 220,173,429,582,624. Extending
the method to a computation with no prescribed contact date would
require a reusable sender or another way to expose an unknown
generated event. This single read gives no such invariant.

## Checks

- [Source and write count](../../../Rule30/QueueVetoCargoSource.lean),
  [costs](../../../Rule30/QueueVetoCargoCost.lean) and [synchronization](../../../Rule30/QueueVetoCargoDates.lean)
- [Retained strip](../../../Rule30/QueueVetoCargoBoard.lean),
  [tap preservation](../../../Rule30/QueueVetoCargoClock.lean) and
  [physical moves and exhaustion](../../../Rule30/QueueVetoCargoStop.lean)
- [Alarm](../../../Rule30/QueueVetoCargoAlarm.lean), [encoding](../../../Rule30/QueueVetoCargoCode.lean),
  [raw assignments](../../../Rule30/QueueVetoCargoData.lean) and [diagnostic](../../../Rule30/QueueVetoCargoControl.lean)
- [Simulation and common read theorem](../../../Rule30/QueueVetoCargoResult.lean)

Run `lake build Rule30.QueueVetoCargoResult` to check the proofs.
The independent [Python check](queue_veto_cargo.py) exhausts the
67,108,864-tick period of the retained strip for n = 0 and finds
the terminal tap at −54. It then replays the true eastern suffix with
a shortened two-hop return. The first alarm there is at tick 330,
followed by a missed heartbeat at 331. Neither the control nor the
veto fires in that replay. The full scheduled flight and the infinite
quiet claim are proved in Lean. The [tests](../../../tests/python/queue_veto/test_queue_veto_cargo.py)
also check source accounting and every appointment through n = 5.
