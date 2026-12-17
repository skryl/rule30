# A cyclic tag stream on westbound Rule 30 pulses

**At every site and tick, signal if the live END flag is present
and the physical bit is zero.** Both indications occur separately
even on inputs that run forever. Their coincidence is equivalent
to empty-tape halting for every cyclic tag program and input.

The [Lean theorem](../../../Rule30/ForwardWeave.lean) concerns a one-way
auxiliary reader on [Queue](../../compass_queue/overview/README.md) with a padded input.
Rule 30 supplies the trigger, travel through 01, collisions, timing
and final zero. The reader supplies trits, finite relay states and
the program. This is a local test on the **combined** system. A
freely translated pattern of Rule 30 cells alone cannot detect halt
on these same starts, by [phase recurrence](../../general/cook/README.md).

## Reading the written zero

On the single rule appending 0 with input 1, the computation is
1 → 0 → empty. The new zero determines the next instruction.

| Tick | Ray | Incoming trit | Cell | Signal |
| ---: | ---: | --- | ---: | --- |
| 3,970,779 | −55 | 1 | 0 | Off |
| 8,165,083 | −55 | END | 1 | Off |
| 8,165,084 | −58 | 0 | 0 | Off |
| 12,359,387 | −55 | 1 | 0 | Off |
| 16,553,693 | −60 | END | 0 | On |

A ray r is site t+r at tick t. Each row above is an actual
measurement. At tick 8,165,083 the END flag passes the earlier
relay. That relay changes it to the appended zero before the
next collision. The single rule appending 1 on the same input
keeps supplying new ones, so no END ever coincides with zero.

## Why a trit is enough

For a finite tape w, number incoming pulses from one. Pulse n
carries the symbol at index v₂(n), or END when that index is
beyond the tape. The first symbol has index zero. For example,
the first eight trits for 10 are

~~~
1  0  1  END  1  0  1  END
~~~

At a relay the odd pulses end in a physical collision. They all
carry the same head. The even pulses continue west. In their own
order they carry precisely the remaining tape. To append A,
let real symbols pass unchanged and replace each successive END
by the next trit for A. This needs just one register modulo
2^|A|. Indeed, if the remaining tape has length m, END occurs
on multiples of 2ᵐ. On its k-th occurrence the index is
m + v₂(k), exactly the position needed to read A.

A fresh collision saves the head. It chooses A from the current
program slot for a one and the empty word for a zero. Every
continuation carries the trit given by this operation and the
next slot. A halted stream stays empty. No relay receives the
tape length, a copy of the tape or a proposed time of use.

[Tape and append](../../../Rule30/ForwardWeaveTape.lean) ·
[Physical arrivals](../../../Rule30/ForwardWeavePost.lean) ·
[Step invariant](../../../Rule30/ForwardWeaveRelay.lean)

## How the pulses route themselves

[Wave](../wave/README.md) releases a message on a fixed word on
one right-moving ray. Westward 01 pairs continue the message.
A mismatch consumes it. The first live stream enters at a tap
reached for the first time. At its first subsequent arrival
the pulse continues until the next fresh tap. The next tap
receives exactly the even pulses of the current tap.

Label every crossed ray with its incoming trit, including the
intermediate sites between relays. On the right site of a pair,
read the current bit. On the left site, retain the flag locally
for one tick and read the next bit of that ray. Rule 30 has now
complemented the old storage bit. At intermediate positions
this writes one. Precisely at the collision it writes zero.

The proof checks all labelled sites, with one trit at most at
each site and tick. Thus a positive test must be on a terminating
pulse carrying END, which means the head was absent. Conversely
the first pulse at a relay for an empty tape carries END to its
collision. The test uses no location comparison or clock.

[Physical cell](../../../Rule30/ForwardWeaveCell.lean) ·
[All occupied sites](../../../Rule30/ForwardWeaveFlow.lean) ·
[Alarm](../../../Rule30/ForwardWeaveAlarm.lean)

## Initializing the stream

For an m-bit input w, install the ordinary Queue row for

~~~
0^(m+1) 1 w
~~~

No relay initially contains a symbol of w. A single activation
on the first pulse follows the [Wave scan](../wave/README.md).
Each visited relay learns its role from the symbols encountered.
It counts arrivals, with no action required between them.

1. The initial zero relay toggles a label every 512 arrivals.
   It receives every second emission. Each additional prefix
   zero counts transitions of the preceding label, toggling
   the new one every 64 changes. After the delimiter each slot
   therefore has width H = 2^(6m+10) in emissions.
2. The delimiter supplies END as the initial digit. Each data
   relay appends one bit to this stream. Every new slot changes
   the label, and no data relay skips a slot. Appending uses the
   preceding saved bit so that the final tentative zero of the
   scan can be discarded.
3. The terminal marks its first renewed arrival and every fourth
   one thereafter as live. These are exactly the pulses with
   total Queue age nH for n positive. The unknown initial age O
   satisfies 0 < O < H. At such a pulse the slot index is
   floor((nH−O−1)/H) = n−1. Hence the initial live trits represent
   precisely w, in order.

The arithmetic is a proof of synchronization. The reader never
computes O, H or the rank of a tap.

[Slots](../../../Rule30/ForwardWeaveSlot.lean) ·
[Bit insertion](../../../Rule30/ForwardWeaveFill.lean) ·
[Visits](../../../Rule30/ForwardWeaveVisit.lean) ·
[Handoff](../../../Rule30/ForwardWeaveData.lean) ·
[Padding](../../../Rule30/ForwardWeaveBoot.lean) ·
[Every fourth arrival](../../../Rule30/ForwardWeaveRelease.lean)

## Scope and replay

All communication between relays travels west on surviving 01
pulses. The relays retain finite state while moving one site
east per tick. Processing an adjacent pair in right-to-left order
lets the outgoing packet move one site west on the next tick.
The formalization describes the resulting arrival and handoff
events. It does not compile those auxiliary states into binary
Rule 30. For a fixed program, local storage per visited ray is
bounded. The number of relay sites grows without bound. Before age
2ⁿ at most n distinct rays have received a collision.

~~~sh
lake build Rule30.ForwardWeave
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_weave.py
python3 -m research forward_weave --rules 0 --word 1 --commands 3 --verify
python3 -m research forward_weave --rules 1 --word 1 --commands 3 --verify
python3 -m research forward_weave --rules 1,0 --word 1 --commands 4 --verify
~~~

The [replay](forward_weave.py) performs every Rule 30 update. It
batches gaps with no live or startup pulses by reusing the exact
trigger period. Use `--single` to check the trigger on every tick
directly. The command limit bounds only the experiment.

| Rules | First alarm in replay | Passage and collision samples | Live cell samples |
| --- | ---: | ---: | ---: |
| 0 | 16,553,693 | 1,013,566 | 24 |
| 1 | None | 885,449 | 22 |
| 1,0 | 133,323,550 | 1,402,581 | 54 |

AVX-512 replay checked these samples and the trigger suffix.
For 1,0 the first appended one drives the second production, whose
zero is then consumed. Twenty distinct relay sites were visited in
520,795 physical collisions. The proof of silence for rule 1 uses
the invariant and the fact that every step restores its one-bit
tape.
