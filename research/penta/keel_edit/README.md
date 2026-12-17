# A single physical bit changes the entire pending queue

[Keel.complement](../../../Rule30/PentaKeelVeto.lean) describes a diagnostic
intervention for **any cyclic tag table, input and reached head**.
Change that one cell immediately before it is sampled. Keep the date,
rules, external arithmetic and earlier observations unchanged. All
subsequent commands agree with the same source starting in the same
phase and with **every current tape bit complemented**. The proof
covers all later writes and the eventual report of exhaustion.

This is a bulk change. The [Keel observer](../keel/README.md) stores the
masked queue in its externally maintained date. A single cell on
the orbit supplies the common change of interpretation. This does
not yield independent edits of arbitrary slots, an intrinsic alarm
or universality for Rule 30.

## Intervene arbitrarily late on one growing trajectory

Use the single rule 11 and input 1. In the unmodified run the queue
at command k is k+1 ones, and the observer never reports. Every
command after the first consumes a generated bit. The whole finite
installation occupies just sites −24 through 2.

Choose any k and flip the physical head at that command. The next
k+1 raw head samples, starting with the changed one, are all zero.
There are no intervening writes. The first positive date occurs
immediately after these k+1 samples. [Double.late, Double.lows and
Double.first](../../../Rule30/PentaKeelDouble.lean) prove this on the very
same installation for unbounded k.

## Exchange two infinite futures

The [matched pair](../../../Rule30/PentaKeelExchange.lean) uses the table
00,01 and inputs 10 and 01. Each now occupies exactly 30 sites,
−27 through 2. Their only initial difference is at −27. At visit 67
the two actual generated heads are at identical dates and coordinates.
One is low and leads to exhaustion. The other is high and leads to
a loop.

A one-cell intervention on the low branch makes the observer follow
the looping branch **at every later visit**, including all write
and read dates and every raw sample. The opposite intervention
causes the first positive date one step later. These experiments
do not exchange the entire Rule 30 rows. They exchange the service
ray and all the observed behavior from that visit onward.

## Proof

[Keel.east](../../../Rule30/PentaKeelEdge.lean) confines every visit to
the right of, or on, the service ray. Nothing initially west of
that ray matters. [Keel.stripFixed](../../../Rule30/PentaKeelStrip.lean)
therefore retains the fixed five-rule exhaustion result with a
smaller installation. If the service ray starts at −2−D, the
finite patch is D+5 cells and both exteriors can be blank.

For any nonempty input, complementing all the input bits also
complements the last bit used in masking them. The loaded masked
symbols and delimiter flags are unchanged. Only the final mask
changes. The [calibration proof](../../../Rule30/PentaKeelMate.lean) shows
that changing the seed this way produces no difference strictly
east of the service ray. It gives opposite phases on that ray.
After trimming the unused west the rows differ in exactly one bit.

At any ordinary time, a single edit on the ray propagates to the
right at exactly one site per tick. This follows from the XOR in
Rule 30 with both cells farther east unchanged. The effect is a
permanent complement of that ray's entire future. The
[edited movie](../../../Rule30/PentaKeelMovie.lean) evolves the actual
single changed row at and after the edit. A subsequent masked read
returns the opposite bit. Each new write samples its own key on
the changed trajectory, and so newly produced bits retain their
intended values. [Keel.correct](../../../Rule30/PentaKeelShift.lean)
verifies the entire continuation.

## Replay

    lake build Rule30.PentaKeelDouble Rule30.PentaKeelExchange
    python3 -m research penta_keel_edit --command 50
    python3 -m unittest discover -s tests -p 'test_penta_keel_edit.py'

The sampler reduces the large dates by the exact return of an
entire right-moving suffix. At the intervention it takes the
complete packed suffix at that date, toggles its low bit once
and evolves the modified suffix. Tests include the first 50
commands of the exchanged future in each direction, a change
at command 256 of the growing run and several other tables.
