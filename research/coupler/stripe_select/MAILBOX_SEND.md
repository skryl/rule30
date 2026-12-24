# A delayed gate drives recurring writes at every higher rank

Two literal inputs A and B compute **Q = (NOT A) AND B**.
Let the [gate](MAILBOX.md) run for a chosen number of turns.
When the incoming bit C arrives, the [register bank](BANK.md)
takes C XOR Q at rank n. Every lower tap holds its independently
specified bit. Thirteen other receivers can take Q at that same tick.

Each rank above n eventually uses the gate result to decide between
a hold and a toggle. The same starting time works for all four
gate inputs at that rank. Its first subsequent emission carries
the new bit. When the lower field returns with this new value
the operation repeats on it indefinitely.

## One row, two directions

At tick t, ray j means physical site j − t. Choose any n lower
bits, any C and any integer m ≥ 0. Let J be the tap at rank n and
T = 105 + 56m. The west has fixed period 28 and the east is blank.

| Initial site | Content |
| --- | --- |
| J − 2T | C |
| J − 2T + 1 through J − 30 | Zeros |
| J − 29 through J − 23 | 11010AB |

For fixed C and lower word, changing A or B changes exactly that
one site. Changing C can also change the western preparation. The
construction uses only the leading data bit of the original
three-bit record. The bank occupies the rest of the western region.
The four-cell occupancy test of the original layout is not assumed.

The code prepares that region using the trajectory of the first
two east-moving sites. Their entire history before T is independent
of A and B. At T the pair reads (C XOR Q, 1) at rays J and J+1.
This is precisely the [bank input](BANK_DISPATCH.md) convention.

For m ≥ 59, each receiver below reads high at T−1 and Q at T.
The offsets are relative to J − 29. The same receivers copy Q
and its complement on alternate turns from tick 3,385 through T,
with four ticks between turns.

```text
93 105 130 134 150 162 177 188 226 294 303 335 370
```

## A common decision time

The three inputs with Q = 0 agree everywhere behind a front
advancing one site east per tick, starting at site J − 27.
Any fixed ray eventually stays behind it. Two observations give
a common time for the truth table.

1. Each settled address is the first ray whose bit differs after
   a half-period. Agreement on the expanding region makes all
   generated addresses and, eventually, their commands agree
   for the three inputs giving zero.
2. The [first-return separation proof](BANK_RESPONSE.md) supplies
   a time at which the other input and the zero reference give
   different changes. Pick it late enough to include the three
   agreeing runs. Such times occur arbitrarily late.

The common choice is the start of the observation. The emission
delays and the rank addresses may depend on Q. The polarity of
the control may depend on the preparation, rank and starting
time. The [four-cell latch](BANK_LATCH.md) also applies to every
rank, with its own local interpretation of all the intervening ticks.

This construction distributes one nonlinear decision. Selecting
the common observation time and comparing the lower field still
take external work. We have no general instruction that replaces
the two input bits and issues another independent request.

## Replay and proof

For n = 0 the next receiver is at ray 118. A change of 1 denotes a
toggle. These are finite checks of all four gate inputs.

| Arrival T | Sample tick | C | Change for AB = 00, 01, 10, 11 |
| ---: | ---: | ---: | --- |
| 105 | 1,622 | 0 | 0, 1, 0, 0 |
| 105 | 1,622 | 1 | 1, 0, 1, 1 |
| 3,409 | 14,838 | 0 | 0, 1, 0, 0 |
| 3,409 | 14,838 | 1 | 1, 0, 1, 1 |

The [replay](coupler_stripe_select_mailbox_send.py) checks 112
preparations across widths zero through two. For the table it
checks the first three returns for each old bit. No sites are
changed during evolution.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_mailbox_send
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_mailbox_send
lake build Rule30.CouplerStripeSelectMailboxSendResult
```

* [Common history](../../../Rule30/CouplerStripeSelectMailboxSend.lean) · [arrival](../../../Rule30/CouplerStripeSelectMailboxSendChannel.lean) · [literal gate pins](../../../Rule30/CouplerStripeSelectMailboxSendPatch.lean)
* [Copying and agreement](../../../Rule30/CouplerStripeSelectMailboxSendFlow.lean) · [addresses](../../../Rule30/CouplerStripeSelectMailboxSendAddress.lean) · [commands](../../../Rule30/CouplerStripeSelectMailboxSendSync.lean)
* [Shared timing](../../../Rule30/CouplerStripeSelectMailboxSendLaunch.lean) · [recurring operation](../../../Rule30/CouplerStripeSelectMailboxSendResult.lean)
