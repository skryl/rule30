# Timing queue commands with travelling markers

A read-only external scheduler at the [Tint endpoint](../tint/README.md)
can time an arbitrary sequence of pops and appends **without storing
either numeric width**. It uses the incoming packets, a one-pass
input, the finite appendant table, and reflected signals on external
lanes. The endpoint reads the same packet at a command as before.

[Result](../../../Rule30/QueueDialPrismResult.lean) proves exact
appointment times and a scheduled alarm equivalent to termination
of each CM2 instance on the fixed five-appendant source.

**The travelling signals provide unbounded external memory.** Their
separations can grow indefinitely. No part of this construction
generates a reflection or a halt pattern inside Rule 30. The existing
Tint stream depends only on the setup scale. The initial word and the
scheduler still determine which packets carry computational meaning.
The proof concerns this observer and leaves Rule 30 universality open.

## One reflection

An age s at the stationary receiver corresponds to ordinary tick
1 + 2s. Emit a slow marker at age e, moving one site on the first
ordinary tick and once every three ticks thereafter. Send a chaser
at age b ≥ e, moving one site per tick. At first contact it turns
and returns at full speed. [Mirror](../../../Rule30/QueueDialPrismMirror.lean)
proves contact after exactly b − e ordinary ticks of chase. Reception
is at age 2b − e. Simultaneous launch and chase return immediately.
The marker and chaser can separate arbitrarily far from the endpoint.

## Finding the rear timing anew for each appended bit

A record means a packet with its first-visit bit set.
[Record](../../../Rule30/QueueDialPrismRecord.lean) proves that these
arrive at ages M, 2M, 4M, … where M is the setup age. The endpoint
never has to compute a record's index.

Consider the first instant F after removing a high. Let H be the new
front width and v the remaining word. For the proof, F = H · (body(v) + 2)
and the rear span is R = H · 8^length(v). The preceding high packet
carried the empty-tail flag. [Range](../../../Rule30/QueueDialPrismRange.lean)
proves that when the tail is nonempty, R/2 < F ≤ R. Hence the first
three records **at or after** F arrive at R, 2R, 4R.

1. Emit a slow marker at F. Chase it at the first record for a one
   or the second record for a zero.
2. Emit another slow marker on the first return. Chase it at the
   third record. The next return finishes the append.

| Bit | First chase | First return | Second chase | Final return |
|---|---:|---:|---:|---:|
| 0 | 2R | 4R − F | 4R | F + 4R |
| 1 | R | 2R − F | 4R | F + 6R |

A single surviving high gives F = R. Appending a one then uses the
immediate return in step 1. If the tail was empty, F = 2R and F itself
is a record. For a zero, emit at F and chase at the following record
2F to return at 3F. For a one, finish at the second subsequent record
4F. Setup uses this same empty case at M to consume the initial word.

[Writer](../../../Rule30/QueueDialPrismWriter.lean) and
[Push](../../../Rule30/QueueDialPrismPush.lean) prove that after each
written bit the new age lies in the required nonempty range for
rear span 8R. No rear pulse train or boundary address survives from
one bit to the next.

## Retuning the front

At ordinary tick one, emit a marker of speed 1/5. Chase at the first
record M. This gives a pulse at M + H₀ where H₀ = M/2. A speed 1/3
marker emitted on one pulse and chased on the next produces a third
pulse at the same spacing. Consecutive reflections overlap. They can
run on alternating lanes.

At entry E the scheduler uses the high or low label, counting eight
further pulses for a high and ten for a low. Call the last pulse F.
It also emits a slow marker at E and chases at F. Its speed depends
only on the label.

| Head | F − E | Speed on ordinary ticks | Next pulse |
|---|---:|---:|---:|
| 0 | 10H | 2/7 | F + 8H |
| 1 | 8H | 1/3 | F + 8H |

[Stretch](../../../Rule30/QueueDialPrismStretch.lean) proves both
delays, with a periodic gait for each speed. [Train](../../../Rule30/QueueDialPrismTrain.lean)
proves that continuing at this new spacing hits every multiple of
8H after F. The writer's finish time always lies on such a pulse.
With no append the next entry is F itself. This also works during
the initial loading pass using pulses of spacing H₀.

[Cycle](../../../Rule30/QueueDialPrismCycle.lean) and
[Move](../../../Rule30/QueueDialPrismMove.lean) combine both lanes.
The pulse after an entry is an already launched event. The endpoint
can act at entry without waiting to learn that pulse's date. The
unbounded index in the synchronization proof just counts how many
periods elapsed before the writer finished.

## Replay

```sh
lake build Rule30.QueueDialPrismResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_prism
python3 -m research.queue_dial.prism.queue_dial_prism
```

The forward replay advances the markers one ordinary tick at a time.
Only contact, return, and the current packet drive the gate. The
replay uses at most four concurrent reflection lanes, including the
writer. Each simulated coordinate represents a marker position. A
separate physical Tint simulation, checked on the native backend,
supplies the packets. A separate cyclic tag interpreter checks the
transcript. On the singleton table appending zero, input `1` gives
a high at ordinary tick 257, the generated low at 1,537, and exhaustion
at 4,097. Tests also cover every integral writer start in the proved
windows through rear span 32, both symbols, and words up to length two.
