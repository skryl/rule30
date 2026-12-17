# A moving NOR chain selects one of two stored bits

Four independent input sites supply two selector inputs and two stored
bits. The first NOR computes the address. The second clears the register.
The third receives the selected bit, writes its complement and hands
the result to the next gate. Both original records are still readable.

The same row keeps visiting new sites forever. At least once in every
two visits, the gate writes the complement of its neighbor back to that
neighbor’s physical location. This includes locations arbitrarily far
beyond the initial data. A separate one-site comparison proves causality
at every such transfer.

## Replay

Run `python3 -m research radial_mux --check` for all 16 ordinary cases and six
single-site comparisons. The optional four digits are p, q, A and B,
in that order. Compare `python3 -m research radial_mux 1110` with
`python3 -m research radial_mux 1110 --change`. The second run flips just
the result at site 1 at tick 1. This switches the later read from B
to A. Each run uses one ordinary packed Rule 30 row. A second computation
checks the exact word recurrence after every visit.

| Tick | Ordinary observation |
| ---: | --- |
| 0 | Sites 1, 2, 32 and 39 hold p, q, A and B. |
| 1 | Site 1 holds e = NOR(p, q). |
| 173 | Sites 2 and 3 hold e and its complement. Sites 205 and 212 hold A and B. |
| 174 | Site 2 holds zero. |
| 346 | Site 3 holds zero. Site 4 holds A if e is one, and B otherwise. Sites 378 and 385 still hold A and B. |
| 347 | Site 3 holds the complement of the selected bit. |
| 519 | Site 4 holds that complement in the next gate. |

The same read law holds if p and q are both one and site 1 at tick 1
is replaced by either address. The comparison also works with p and q
both zero and A different from B. The ordinary table has no restriction
on any of its four inputs.

## Continued operation

At tick 173k, let the first operand be at j+1 and the second at j+2,
where j = k. Site j is high. Thus site j+1 at the next tick holds
NOR of the two current cells. Fourteen ticks convert that bit into
the outgoing carrier at boundary j−14. Read it at site j−13+i at
relative tick 17+10i for each i from 0 to 14. The receiver then puts
it at j+2 at relative tick 173. This is the first operand of the next
gate. The entire controlling half-line returns one site farther right.
The construction accepts *every* right half-row, including one in
which either or both current operands have been changed.

A high first operand forces the next first operand low. Consequently
every two visits include one with a low first operand. At that visit,
the actual answer is the complement of the second site. Replacing
the second site by either bit changes all these readings accordingly.
All rays starting farther right agree between the two copies at all
later ticks. A single periodic left background and blank right background
work for every finite initial word.

The moving chain does not have a stationary alarm. The selection
theorem covers one addressed read. The unbounded transfer theorem
covers the current raw bits of successive sites. It gives no guarantee
of repeated random access to those two records.

## Lean entry points

Import `Rule30.Quad.RadialMux`. The names below are in
`Rule30.Quad.Radial`.

| File | Result |
| --- | --- |
| Flight | The fourteen-tick sender and eight-tick receiver work with arbitrary right exteriors. |
| Radial | `Ready.gate` and `tail` prove the chain and common backgrounds. |
| RadialTransfer | `Ready.recurring` and `unbounded` give the transfer and one-site tests. |
| RadialWord | `replay` gives the packed word at every gate. |
| RadialMux | `Mux.set`, `separate`, `issue`, `autonomous`, `one_change` and `override` give the selected read and the diagnostic comparison. |
