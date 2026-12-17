# A two-cell physical register on the Flare line

A repeated pulse can be rejected on one visit and accepted on the
next occurrence. Two cells keep the deciding state between visits.
Rule 30 writes those cells, tests them and carries the first qualified
event to a fixed detector. The register works with or without the
[western cutoff](../valve/README.md).

## One orbit, two different responses to 29

In the example, sites 33 and 34 hold s, packed with site 33 as the
low bit. During round j take the five successive readings of site 35
on ticks 11j plus offsets 0, 4, 5, 7 and 10. Pack them low bit first
as p. A high first sample sends a report only when s is zero.

| Round | Patch A, s | A, p | Patch B, s | B, p |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 3 | 13 | 3 | 1 |
| 1 | 2 | 11 | 2 | 10 |
| 2 | 1 | 12 | 1 | 14 |
| 3 | 2 | 17 | 1 | 12 |
| 4 | 0 | 29 | 2 | 29 |
| 5 | | | 3 | 7 |
| 6 | | | 2 | 17 |
| 7 | | | 0 | 29 |

The patches differ initially only at **site 38**. At round four,
all five sampled values match. A sends. B rejects and changes its
register to 3. B receives the same five values again on round seven
and sends this time.

Use the same western preparation for both patches, with closure at
tick 95. Read only `000010011` at sites 6..14, on every tick. The
detector first fires at **84** on A and remains silent forever on B.
Closure at 117 still suppresses B on a tie. Moving closure to 128
allows B's first report at **117**. These comparisons use separate
initial rows. Nothing is edited during evolution.

## Exact update on any continuation

Use the period-143 [Flare](../../compass_queue/flare/README.md) plate and put
a = 9+13n. Start with B(47+i−a) at each i below a and the packed
eleven-bit prefix 632 (`0x278`) starting at a. Every higher cell is
unrestricted. The register sits at a+11 and a+12. Its input sample
site is a+13. The following is the physical transition on each miss.

| Current s | Sample word p | Next s |
| --- | --- | ---: |
| 2 | 17, 20 | 0 |
| 2 | 10, 11, 13 | 1 |
| 2 | 26, 27, 29 | 3 |
| Other | 14, 15 | 1 |
| All remaining misses | | 2 |

In each case the same eleven-bit prefix returns after eleven ticks.
When s = 0 and p is odd, the next prefix instead becomes 376. It
launches the westbound wave after one additional round. On the plain
line the first such round j gives the first `0011` at −2..1 on tick
11j+40+26n. If no round qualifies, that detector stays silent forever.

For n ≥ 1 the western countdown may be added. The nine-cell report
date becomes 11j+40+26(n−1), subject to the strict cutoff. Each miss
updates both the two-cell value and the remaining distance to the
western front. The theorem uses values in the merged orbit.

Here n = 1. Install the 17 bits of `0x03a78` on A and `0x13a78`
on B starting at site 22, with zeros to the right. The western
patch for deadline d occupies 143(d+1) cells through site 21 and
uses the same left period on both branches.

## Scope and checks

The five sampled bits describe what the ordinary cells do. They
are read by the proof and replay only. A user of the alarm needs
none of the register reads, the transition table or the round clock.
The high continuation evolves on every tick. No method for feeding
an arbitrary prescribed sequence of letters into this register is
assumed or proved. This is a physical control component. It does
not yet implement a cyclic tag appender or detect unrestricted tag
halting.

* [RegisterMask](../../../Rule30/ForwardLoomRegisterMask.lean) and
  [Register](../../../Rule30/ForwardLoomRegister.lean) check all 8,192
  thirteen-bit continuations needed within one round. A light-cone
  proof extends the table to arbitrary rows.
* [RegisterLoop](../../../Rule30/ForwardLoomRegisterLoop.lean) proves every
  return and the first-event law without a deadline.
* [RegisterValve](../../../Rule30/ForwardLoomRegisterValve.lean) and
  [RegisterRow](../../../Rule30/ForwardLoomRegisterRow.lean) prove the merged
  timing criterion, both updates and finite installation.
* [RegisterPair](../../../Rule30/ForwardLoomRegisterPair.lean) proves the
  one-site separation, both histories and both outcomes above.

~~~sh
lake build Rule30.ForwardLoomRegisterPair
make orbit_fast
python3 -m research forward_loom_register --long
python3 -m unittest discover -s tests -p test_forward_loom_register.py
~~~

The [replay](forward_loom_register.py) also checks a longer ordinary
run without the western strip. The 64-bit seed `0x97567d6487d25a78`
passes through 965 rejected rounds before a request and first reports
at tick 10,681. This particular length is a numerical example. The
Lean recurrence and first-report criterion have no round bound.
