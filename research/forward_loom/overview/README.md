# Write-once control on the original Queue pulses

An ordinary [Queue](../../compass_queue/overview/README.md) row supplies a sequence of
westbound 01 pulses. An auxiliary relay at each new command reads
**one bit, once**. Every return to that relay uses the same decision.
Three wires carry data, the end of the data and the instant to read.
There is no register counting returns to a live instruction.

In empty-tape mode the detector reports exactly once if the computation
halts, and never otherwise. In marked mode it reports each one read at
the chosen cyclic tag instruction. The [Lean proof](../../../Rule30/ForwardLoom.lean)
covers every finite input and table, with no padding or deadline.

The detector sees an armed handoff on a physical zero. **The handoff
and its arming are auxiliary.** In fact, the existence of an armed
handoff already implies the source event. The zero identifies the
single receiving site. This leaves the [intrinsic marker problem](../../general/cook/README.md)
open for Rule 30.

## How the three wires carry the tape

A burst starts at a physical front. Subsequent ticks are read on the
same moving ray, one site farther east per tick. At each relay the
three auxiliary signals have a simple interpretation.

* The data wire pulses at the positions of all ones written so far,
  including ones already consumed.
* The rear pulses immediately after the last written bit.
* The probe pulses at the index of the next unconsumed bit.

At the first collision read data on the probe pulse. Fix the
corresponding appender forever. On a one, use the current program
entry. On a zero, use an empty appender. On every future passage one
gate per letter of the appender delays the rear one tick and places
the letter at the old rear. The probe is delayed one tick in total.
No earlier data pulse moves. Zeros need no data pulse at all.

For example, the table 1,0 on input 1 first appends a one. That
generated one enables appending a zero. The zero is consumed, and
then the probe and rear arrive together. The following actual ticks
include the time for the physical carrier to reach each site.

| Relay ray | Written so far | Probe index | Sample tick | Result | Next collision |
| ---: | --- | ---: | ---: | --- | ---: |
| −30 | 1 | 0 | 22,798 | 1 | 30,993 |
| −35 | 11 | 1 | 30,993 | 1 | 63,761 |
| −36 | 110 | 2 | 63,763 | 0 | 129,299 |
| −39 | 110 | 3 | 129,301 | Empty | 260,372 |

Marking slot 1 gives the signal at tick 63,761 on the generated
one. Empty-tape mode gives the signal at 260,372 instead. The two
tests use identical Rule 30 spacetime.

## Why the contacts matter

[Wave](../../forward/wave/README.md) triggers on one word on a single moving ray.
The first front reads the input via a chain of activations. Each
station keeps the **preceding** digit received with its activation.
The extra zero at the end of the Wave scan therefore contributes
only the last true input bit. The first data path starts with an
empty burst. Its rear and probe start together.

A relay learns its type on the next physical arrival. In case it is
the terminal of the input scan, it has already sampled the provisional
choice on its very first burst. The terminal is the first command
relay. It releases the next activation on the first return, as does
each subsequent command relay.

Every activation must cross the actual 01 pairs. On the first
mismatch it stops. Reversing **any** interior passage reading in a
diagnostic test prevents this handoff from reaching its original
destination. It is the actual first departure that installs a new
relay. The emitted label is tested on all occupied sites against
the cell just written by Rule 30. This cell reads one during passage
and zero at the new relay.

The markings are stationary in coordinates moving one site east per
tick. Each burst propagates through the moving rays in the same order
as its carrier. The two tests in a pair share one tick. The following
pair is one site west one tick later. One delay gate holds a pulse
for a tick on its own moving ray.

## Timing and state bounds

At contact rank k, incoming fronts are P·2ᵏ ticks apart, where P is
the header's physical period. The header has d data bits and every
appendant has length at most 2ᵈ. All outgoing wires at this relay
have drained after offset (k+1)·2ᵈ. This is strictly less than
P·2ᵏ. No two bursts use the same delay gates at once. In particular
the first sample is ready before the next arrival releases the
activation. The timing proof uses ranks and periods. The gates do
not have access to those numbers.

The program slot can travel on the primary front, advancing once
per active relay. At a live instruction the only permanent data
choice is a bit. There is also a mark for the installed relay,
a pending activation until its first return and, in empty-tape mode,
a pending coincidence flag. The input scan uses its original finite
state and visited marks. Before age 2ᵏ there are at most k command
relays. Thus the total auxiliary storage can still grow without
bound.

The [earlier trit construction](../../forward/weave/README.md) passes a single
trit per pulse and needs an evolving counter per appender. The
trade here is a burst whose duration can grow and a fixed chain of
one-tick gates per appender. The Lean model describes arrivals,
wire equations and propagation, without claiming that the added
wires can be implemented by binary Rule 30.

## Proof and replay

* [Burst](../../../Rule30/ForwardLoomBurst.lean) proves the three wire
  equations, data retention and the latch update.
* [Window](../../../Rule30/ForwardLoomWindow.lean) and
  [Load](../../../Rule30/ForwardLoomLoad.lean) bound the service times and
  recover the unpadded input.
* [Relay](../../../Rule30/ForwardLoomRelay.lean) and
  [Chain](../../../Rule30/ForwardLoomChain.lean) advance the whole tape
  invariant, including all later arrivals at a relay.
* [Archive](../../../Rule30/ForwardLoomArchive.lean) proves every emitted
  letter has a later reader with the same bit. Changing just the
  selected auxiliary data pulse changes the stored answer.
* [Signal](../../../Rule30/ForwardLoomSignal.lean),
  [Route](../../../Rule30/ForwardLoomRoute.lean) and
  [the final theorem](../../../Rule30/ForwardLoom.lean) give exact activation,
  slot traversal, sparse storage, both alarm equivalences and
  uniqueness of the empty alarm over all sites and times.

~~~sh
lake build Rule30.ForwardLoom
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_loom.py
python3 -m research forward_loom --verify
python3 -m research forward_loom --mark 1 --verify
python3 -m research forward_loom --rules 11 --commands 5 --verify
~~~

The [replay](forward_loom.py) ticks each delay element on every
occupied burst, including gaps between data pulses. Intervals with
no active wires can be batched by the exact trigger period. Use
`--single` for a trigger check on every tick. AVX-512 replay of the
table above verified all 2,744 strip cells, 11 activation cells and
the trigger. For table 11 on input 1 the tape grows by one on every
step. Across five handoffs, replay checked 6,839 strip and 13
activation cells, with no alarm. The command cap is a replay limit.
