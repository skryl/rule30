# A fixed receiver for bounded Track warnings

For any finite quota `h`, prepare a single Rule 30 row with fixed periodic
tails. Observe only cell 2, starting at tick zero. Report two consecutive
zeroes. For the compiled eight-phase Track inputs, the following are
equivalent by [Quota.precise](../../../Rule30/QueueDialQuotaResult.lean).

* Cell 2 reports at some time.
* The moving machine reaches the phase-2 ten-cell warning by command `h`.
* The Track tape first empties by command `h + 30`.

A miss stays quiet forever. The quota is an installation parameter. Changing
it changes the row. In particular, a halt beyond this range can be missed.
The existential results `Quota.compiled`, `fixed`, `twin` and `script`
quantify over different installations. They leave the single-row
universality problem open.

## How the physical decision works

1. [Reverse](../../../Rule30/QueueDialQuotaReverse.lean) generates candidates without
   inspecting the input. Starting from `1000000000` at each rank through
   `h`, undo each phase in reverse order. For an appendant `a`, a current
   word `v` always has predecessor `0v`. When `v = r a` there is also
   predecessor `1r`. This exhausts the possibilities.
2. [Program](../../../Rule30/QueueDialQuotaProgram.lean) compares a copy of the input
   against all candidates with a four-state Duet circuit. Two bits record
   whether all previous candidates failed and whether this comparison is
   still equal. Each comparison instruction uses just one literal input bit.
   Instruction count depends on program, quota and tape length. The
   predicate `window` accepts a ten-cell tape at either possible phase.
   [Catalog](../../../Rule30/QueueDialQuotaCatalog.lean) proves that any later
   occurrence has an earlier phase-2 warning on the compiled family.
3. [Outlet](../../../Rule30/QueueDialQuotaOutlet.lean) uses two adjacent clear cells
   to transfer the physical result to a Flare input in one tick. The
   [receiver](../../../Rule30/QueueDialQuotaReceiver.lean) produces a travelling
   pulse on acceptance or a permanent shield on failure, even with arbitrary
   eastern data beyond the protected outlet.
4. [Sensor](../../../Rule30/QueueDialQuotaSensor.lean) installs the literal moving
   program and tape in the same row. Every live command has a unique parse
   and next move. With moving period `p`, the Duet start time is
   `S = 143 p · 5 · 2^(h + 30)`. On success the genuine empty command
   occurs before `S`. For `m` padded instructions let `D = 155 + 3040 m`.
   The first report ends at `S + D + 149 + 572 (D + 1 + S)`. No clock
   arithmetic is needed by the observer.

The two computations share an initial tape value. The comparator receives
its own copies of input bits and can decide independently of the moving
execution. Sending a warning directly from the moving execution at an
unbounded date remains open.

## Check

```sh
lake build Rule30.QueueDialQuotaResult
python3 -m unittest discover -s tests -p test_queue_dial_quota.py
python3 -m research queue_dial_quota
```

The finite checks compare the backward catalogue and the forward queue for
all nonempty program words up to two bits and all inputs up to three bits
at five quotas. With program `0` and quota 10, inputs `0` and `1` both use
404 instructions. Only `0` triggers. Raising the quota to 30 also admits
`1`. The native replay starts at the last Duet frame with a shortened
western corridor and checks the transfer, pulse or shield, and site 2
through tick 754. The Lean proof covers the full installation and all time.
