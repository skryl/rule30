# A periodic address for three ordered children

[Swift](../overview/README.md) samples site 220 once every 139,074 ticks
and emits up to three highs at site −1. This construction gives each
high a unique later slot, in order, **with expansion nine**. A periodic
western controller physically closes unused slots. The order proof
needs a copy at each eligible destination. How to achieve all these
copies on a single unedited orbit remains open.

## A fixed return line for every input

Let W be the initial Triad word. For the fixed interpreter, set d = 17,
R = 9^36 and N = R times the length of W. Slot j uses a trit s(j)
determined by j modulo R. The [fixed line](../../../Rule30/PentaTollSwiftLine.lean)
has one delay for the entire family. Each of the three outgoing taps
i in slot j gets a destination

    R + 9j + 3i + s(j),    i = 0, 1, 2.

The [finite preload](../../../Rule30/PentaTollSwiftLine.lean) puts one high
at R(|W|+k) + root(W[k]) for each k below |W|. All these slots lie
in the interval from N inclusive to 2N exclusive. At an open pickup
ask for the OR of that preload and the returning high, with no other
admitted highs. This is [Gate.LineReturns](../../../Rule30/PentaTollSwiftStationary.lean).

A low slot cannot send a high. Induction on dates then forces the
first N slots low. Even the earliest possible returning high is at
least R + 9N, so preload and live copies cannot collide. For every
k, [Line.fifo](../../../Rule30/PentaTollSwiftLineQueue.lean) recovers W followed
by all high labels among the first k outgoing taps, exactly after

    R + 3 max(3N,k) slots.

This handles even an empty W. The shift of the preload leaves the
western schedule and all destination formulas independent of W.
[Gate.lineStationary](../../../Rule30/PentaTollSwiftStationary.lean) proves
the conditional detector and termination laws on that schedule.

## Restarting on the actual orbit

There is a second way to use the fixed line. It gives an intrinsic
[simulation relation](../../../Rule30/PentaTollSwiftSimulation.lean) on ordinary
Rule 30 rows. The same line hypothesis is still needed to enter the
relation. Each later source step has its own local criterion.

Skip the N silent slots. The next D = R + 8N slots contain W. Call
this interval a frame. In coordinates relative to the new origin the
future copies are at

    D + 3k + s(floor(k/3))     for outgoing tap k.

The [channel](../../../Rule30/PentaTollSwiftChannel.lean) is specified by these
copies and the labels of the high taps. It allows any initial contents
in the first D slots. After skipping another j slots, an outgoing tap k
is the old tap 3j+k. The new offset is therefore D+8j. If j is a multiple
of R, the labels and trits are unchanged. In particular, consuming
a whole frame leaves offset 9D.

[Loaded](../../../Rule30/PentaTollSwiftInstruction.lean) requires a cold packet
(both bits zero), the standard western program, a channel and the
correct labels among the first D accepted slots. It mentions no
previous orbit or future source configurations. A complete frame
implements one Triad pass. A source step consumes either one pass
or four, with no alarm in between for a live instruction.

| Instruction | Elapsed slots | Next frame width | Detector hits |
| --- | ---: | ---: | --- |
| Increment | D | 9D | None |
| Decrement or zero test | 820D | 6561D | None |
| Halt | D | 9D | At least one |

Here 820 = 1 + 9 + 81 + 729. The alarm interval includes the starting
tick and excludes the ending tick. The packet and program are exactly
restored at each instruction boundary. [Gate.lineUpdates](../../../Rule30/PentaTollSwiftStationary.lean)
therefore gives a new loaded installation for every simulated
instruction directly on the original orbit. At elapsed slot j its
width is R + 8j. The input has advanced to the new source state.
The detector is stationary throughout.

### Where the updated word lives

[Line.recover](../../../Rule30/PentaTollSwiftStorage.lean) recovers W at **any**
slot j from zero through N using the next 139074(2N−j) eastern cells,
starting at site 8. Hence different initial words of equal length
must differ there at each such snapshot. After starting the machine,
[Loaded.decode](../../../Rule30/PentaTollSwiftEast.lean) recovers the current
source word from 139074D eastern cells at each instruction boundary.
It restores the fixed western program, the standard cold packet and
those cells. Every right continuation beyond them gives the same
decoded word. This is a finite decoder, with a large upper bound on
its cost.

[Format.finite](../../../Rule30/PentaTollSwiftEast.lean) also identifies the
entire new row when the original input was finite. At tick t a word
of length |w|+t followed by the evolved periodic tail suffices. The
tail retains the same period length, though its bits may change.
These statements require the physical channel on the original row.
They do not produce an initial word that realizes it.

## A second timing law

A shorter initial wait is possible when the line may depend on |W|.
In [Pipe](../../../Rule30/PentaTollSwiftPipe.lean) replace R in the destination
formula by N and start the preload at zero. The same fixed western
program works for both laws.

The labels and trits are fixed before the input is known. The physical
pickup on a positive slot m is site 220 at tick 139074m − 344. Slot zero
has no incoming bit. The [test](../../../Rule30/PentaTollSwiftPermit.lean) requires
the following only at dates enabled by the western controller.

* In period k before N, the pickup is high exactly at Rk + root(W[k]).
* At N + 9j + 3i + r, for r in 0, 1, 2, the pickup is high exactly
  when r = s(j) and tap i of j is high.

There is no external gate in the theorem. Ineligible arrivals are
physically suppressed by using a [protected second turn](../../../Rule30/PentaTollSwiftPair.lean).
On every eligible slot the open turn takes the actual eastern bit.
[Gate.register](../../../Rule30/PentaTollSwiftGate.lean) proves the resulting
bit at site 4 for every finite eastern word and periodic continuation.
On a closed slot the entire alarm window and all three outgoing taps
are silent. No unrelated raw high can be admitted there.

[Gate.stationary](../../../Rule30/PentaTollSwiftGate.lean) then gives eventual
occurrence of the fixed plate iff the input machine terminates. The
single-site detector fires arbitrarily late in precisely those cases.
The remaining assumption for this second law is **Gate.Returns**
on that same row. Both laws exclude extraneous highs at **open**
dates. Finding finite eastern words realizing either law with a
common right period remains open.

## How to recover the label

Each possible token a already has an ordered triple of successor
labels, independent of the phase. [Panel](../../../Rule30/PentaTollSwiftPanel.lean)
determines which positions in that triple can light up. Unused positions
can carry a dummy label. Write edge(a,i) for label i.

The [decoder](../../../Rule30/PentaTollSwiftAddress.lean) uses base-nine digits
of the form 3i + r. The high trit i records the chosen tap, and the
low trit r carries a single bit or the frame delimiter 2. Label indices
use d bits, least significant bit first. In the fixed alphabet there
are 719 × 46 × 3 = 99,222 labels.

1. To encode a root, start at zero and append its d bits as base-nine
   digits. Append two digits 2, 2. A double delimiter lets the decoder
   read these bits directly.
2. At the start of a frame store the current label as its seed. Send
   one bit of this seed on each of the next d generations, followed by
   one delimiter. A child takes the path digit 3i + r. The same r is
   used for all three children.
3. At a delimiter after a regular frame, recover the previous seed
   from the d bits. Follow the d + 1 recorded taps starting from that
   seed. This gives the new seed regardless of which taps were taken.
   Inside a frame, follow just the taps since the latest delimiter.

This reads at most two frames, so adding a multiple of R changes
neither the label nor the outgoing trit. In particular the shift by N
in the destination law leaves the decoder unchanged. The proof
[Valid.next](../../../Rule30/PentaTollSwiftAddress.lean) carries the invariant
that the bits already present in a partial frame are precisely the
corresponding prefix of its seed. [Pipe.valid](../../../Rule30/PentaTollSwiftPipe.lean)
derives this property for every actual incoming high from the channel
law. A slot with a low input cannot emit a high.

The controller enables a slot m exactly if m mod 81 = 20 (the reserved
root suffix) or floor(m/9) has a delimiter within d + 1 digits and
m mod 3 equals that parent's trit. The trit needs one fewer digit than
the label, as the last step of a frame always sends the delimiter.
Thus [the enable bit](../../../Rule30/PentaTollSwiftPermit.lean) also has period
R. Apart from the reserved root candidate, at most one slot in each
aligned group of three is eligible. The first eighteen are closed.
This condition is a syntactic filter. Some admitted slots need lows.

## Why the timing law suffices

After N + 3k slots, [Pipe.fifo](../../../Rule30/PentaTollSwiftQueue.lean) says
the received high labels equal W followed by the high labels of the
first k outgoing taps. This proves Swift's order condition for a **new**
fixed periodic labeling. The original labeling in Swift.stationary
and the new one in Nine.Gate.stationary are different installations.

## Tests for a physical return

The schedules are demanding even for immediately halting inputs.

* Under [Pipe](../../../Rule30/PentaTollSwiftGaps.lean), the first 20 slots
  are empty. Each empty slot gives nine empty descendants. Put
  a(0) = 0 and a(k+1) = N + 9a(k). There are 20 × 9^k consecutive
  empty slots starting at a(k). Under the [fixed line](../../../Rule30/PentaTollSwiftLineMask.lean)
  one can start instead with slot 2N and expand by the same factor
  from there.
* Under **either** law, [the density bound](../../../Rule30/PentaTollSwiftDensity.lean)
  gives at most 2 × 3^d accepted highs in **every** sufficiently
  late interval of 9^d + 1 slots and at most 6 × 3^d high taps there.
  The window may start anywhere. Its parents always fit within
  9^(d−1) + 1 slots, and each parent can light at most three taps.
  Closed pickup sites may take arbitrary raw values.
* [The pressure theorems](../../../Rule30/PentaTollSwiftStationary.lean)
  exclude eventual periodicity of the entire histories at −1, 4,
  and 220 for every input. Triad has nonempty generations forever.
  A periodic gate acting on an ultimately periodic pickup would
  still produce an ultimately periodic stream.
* [Remote](../../../Rule30/PentaTollSwiftMemory.lean) forces a particularly
  strong test of eastern memory. For any w there must be arbitrarily
  late pairs of snapshots on **one** orbit with identical future
  programs, agreeing everywhere below 8+w. The two orbits from
  these snapshots have identical packets and no admitted highs for
  n slots, with w < n ≤ R 2^w + w + 1. At the next open test one
  pickup is low and the other high. A connected path of sensitive
  differences reaches that pickup from a site at least 8+w. The
  proof takes 2^w+1 snapshots a program period apart just before a
  high following a long gap. Two must agree on the eastern prefix.

The [uniform triple hold](../../../Rule30/PentaTollSwiftRepeat.lean) uses
another static gate. The resulting condition asks for a preload plus
one stretched outgoing bit per three slots.

## Exact waits required at one fixed starting phase

A proposed solution also has to supply the following behavior of
the **physical** stationary receiver. [Gate.lineStorage](../../../Rule30/PentaTollSwiftStationary.lean)
derives both tests from the fixed line on any one instance. Their
proofs only require arbitrarily long silent gaps and arbitrarily
late highs on the same periodic station.

* [Idle.standby](../../../Rule30/PentaTollSwiftIdle.lean) yields a single
  initial row on which every admitted bit is low forever. Start
  with the original western program and a standard packet carrying
  a fixed q and a low b. For any width w and wait t, a second row
  can agree on all sites below 8+w, stay silent for at least t slots,
  and then admit a high. The proof takes actual snapshots at
  multiples of the program period. Repeatedly [choosing the next
  eastern bit](../../../Rule30/PentaTollSwiftLimit.lean) while keeping
  arbitrarily long waits possible yields the limiting row. Its
  eastern tail need not be periodic or computable.
* [Idle.delays](../../../Rule30/PentaTollSwiftDelay.lean) gives a fixed packet
  and a fixed residue r below R for which **every** delay
  n = R(k+1)+r is possible. For each k there are arbitrarily late
  snapshots on the original orbit, aligned with the start of the
  western program, whose first accepted high is exactly n slots
  later. One such trial needs only its first 139074n eastern bits
  from site 8. Everything beyond them can use any fixed periodic
  tail. The proof slides the start of a long wait forward by whole
  program periods, and uses the finite number of residues to keep
  one ending phase at every scale.

Those two tests allow the initial phase bit to come from the silent
interval. It can be high. The fixed-line simulation imposes a stronger
condition. At each instruction boundary the leading run of low slots
grows by at least ninefold. [Loaded.waits](../../../Rule30/PentaTollSwiftCold.lean)
therefore supplies arbitrarily late long waits with **both bits zero**.

[Gate.lineTimers](../../../Rule30/PentaTollSwiftStationary.lean) gives a single
all-time silent row with the standard cold packet, and a family of
finite words giving each delay R(k+1)+r from that same packet and
program, for a single fixed r. The words for these exact waits have
length 139074 times the delay. Any periodic right continuation works,
chosen after the word. Separately, finite words agreeing with the
silent row through any requested width can wake after any prescribed
lower bound. The [proof](../../../Rule30/PentaTollSwiftWait.lean) does not
require those latter waits to land on the specified progression.

### A single remote input bit

[Gate.linePulses](../../../Rule30/PentaTollSwiftStationary.lean) requires a
pair of **unedited finite inputs** for every distance w and wait t.
For some n > t each input has 139074n bits, and they differ only at
one site s in the range

    8 + 139074t + w ≤ s ≤ 139074n − 124.

With **any** common right period both packets start cold and no
pickup is admitted high before slot n. At n exactly one input wakes.
[The proof](../../../Rule30/PentaTollSwiftPulse.lean) gradually splices a waking
prefix onto the silent row until a single bit changes whether there
is a high through the chosen horizon. It keeps the first high of that
pair and truncates both inputs outside its light cone. This diagnostic
does not require either of the two new inputs to implement a full
return channel.

## Reproduce

```sh
lake build Rule30.PentaTollSwiftStationary
python3 -m research penta_toll_swift_nine --fixed --x 1 --visits 125
python3 -m research penta_toll_swift_nine --x 1 --visits 125
python3 -m unittest discover -s tests -p test_penta_toll_swift_nine.py -v
```

The sparse [replay](penta_toll_swift_nine.py) holds a queue of dates
externally and computes the short header contacts by Rule 30. It
decodes every label from the date alone. The transfer example starts
reporting at visit 78, giving 47 reports in 125 visits. A separate
nonhalting increment loop exceeds 100 outstanding events by visit
2,000. These examples use small direct controllers. The fixed universal
table is tested across four frame renewals without materializing its
whole period. A second replay keeps only relative dates, the frame
width and the current phase. Tests compare it with the absolute queue
and an independent counter interpreter after each source step, including
both decrement branches and repeated halts. These are finite checks
of the address arithmetic.
