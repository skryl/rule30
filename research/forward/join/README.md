# A shared zero signals Queue halt

**At every tick from the initial row, signal if the two right-hand
probes occupy the same cell and that cell is zero.**

The test takes place at one physical site. It has no clock, side
selector, mode, history or fixed landmark. Both probes move at
most one site per tick. The [Lean theorem](../../../Rule30/ForwardJoin.lean)
proves equivalence with cyclic tag halting for every program and
input on the original [Queue encoding](../../compass_queue/overview/README.md).

The probes belong to the two adjacent pairs of the
[meeting construction](../rhythm/README.md). The front follows
the current symbol. The rear follows the last rank of the next
available digit, advancing with every actual write. Their steering
still uses four origin walkers, unbounded positions and signals
between distant parts of the controller. The alarm involves two
external probe labels as well as a Rule 30 bit. An intrinsic
Rule 30 halt pattern remains open.

## Why the cell matters

The probes first meet on a **one** during setup, so coincidence
alone would give a false positive. At the end of a computation
the probes meet again. This time they remain together. If the
first common bit is one, the Rule 30 update makes the next common
bit zero precisely one tick later.

At contact the site's right neighbour is always one. In the
preceding westward search the pair was 01, making this neighbour
one by the local rule. The [contact lemma](../../../Rule30/ForwardJoinContact.lean)
also covers searches resumed from earlier contacts. Moving east
one tick from the contact reads

~~~
new bit = old bit XOR (1 OR anything) = NOT old bit.
~~~

[The site calculation](../../../Rule30/ForwardJoinPhysical.lean) identifies
the measured value with a literal cell of the ordinary orbit.
The two sensors are passive and make no change to the row.

## Why no other meeting can trigger

* **Header.** While the front samples two stationary columns, the
  rear follows the source. The [bounded-speed itinerary](../../../Rule30/ForwardJoinHeader.lean)
  brings them together exactly at the first strobe P, on a one.
  The rear leaves west on the next tick and cannot return to the
  waiting front during the setup sweep.
* **Nonempty reads.** Let n be the number of consumed bits, w the
  tape and k = 3(n + |w|). The current read selects rank at most
  k. The marker is on rank k+2. Strictly decreasing tap positions
  leave at least two rays between selected sites. Even after
  rounding to the right probes, the front stays strictly ahead.
* **Writes.** The front holds both rays. The rear moves farther
  away, including during [the search for every appended digit](../../../Rule30/ForwardJoinWrite.lean).
* **Empty.** Let Q = 2ᵏ. At nominal age 130Q the tentative zero
  selects rank k+1. When this brings the right probes together
  the shared bit is already zero. Otherwise the next search at
  140Q brings them together on the marker. The [first signal](../../../Rule30/ForwardJoinRead.lean)
  follows on arrival or one physical tick later.

These ages and ranks are proof coordinates. The alarm can be
expressed pointwise as the presence of both probe labels on a zero.

## Independent replay

~~~sh
lake build Rule30.ForwardJoin
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_join.py
python3 -m research forward_join --single --verify
python3 -m research forward_join --rules 1,0 --word 1 --events 5 --verify
python3 -m research forward_join --rules 01 --word 1 --events 1 --verify
~~~

Rules 1,0 with input 1 generate two writes. The first output is
read as the next command, which produces the final zero.

| Tick | Shared site | Cell | Alarm |
|---:|---:|---:|---|
| 256 | 254 | 1 | Off |
| 18,348,308 | 18,348,266 | 1 | Off |
| 18,348,309 | 18,348,267 | 0 | On |

[The executable](forward_join.py) stops there. An independent
AVX-512 replay checked the three shared bits and 70 sampled pairs.
The optional `--echo` audit continues through tick 28,834,068.
Rule 0 with input 1 meets the earlier case at tick 532,049.
The two-digit production 01 has only its setup meeting through
tick 33,772,041.
