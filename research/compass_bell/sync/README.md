# Three synchronized heads for Bell

Every fixed marked cyclic tag table and terminal payload has a receiver
that observes **only the current Rule 30 row**. Three heads move through
the [Bell](../overview/README.md) diagram together. Each step of time carries
all three one cell to the right. Within a row, each head can read its
current bit and move left or right. The output is a single cell on ray 9
of the ordinary, unedited diagram.

This removes the time separation of the [forward heads](../heads/README.md).
It still takes **two unbounded external registers**. The positions of
two heads retain a record depth and a signed timer. Horizontal travel
between ticks can be arbitrarily long. The control knows the fixed table
and may have many states. This gives an exact way to select a physical
signal. It leaves the direct local alarm and universality questions open.

## A physical origin for the heads

At every tick the rightmost failure of the 143-cell period is ray 6.
In the Bell carrier, bits 6 and 149 differ and every higher ray agrees
with its 143-shift. The right-moving local rule
`X'(i) = X(i) XOR (X(i+1) OR X(i+2))` preserves this rightmost
mismatch. Consequently a head anywhere at ray 6 or farther right can
recognize ray 6 by comparing its current bit with the bit 143 places
to the right and returning. This works for every installation.

Start the three heads at rays −2, 6 and 6. The first one is the probe.
The second retains the longest blank run seen so far, represented by
the distance from ray 6 to the head. The third stores a signed timer
using its distance from 6 and a sign bit in the control. No coordinate
or position test is supplied to any head.

At every 32-tick strobe the probe starts on the source one at ray −2.
To test a new record, move the probe left until the first one. For
each left move, move the record head left unless it is already at its
origin. Remember whether it ever had to stay. Now move both right in
lockstep until the probe reaches the next one. This is the source.
The record head has retained the greater of the two depths. The
remembered flag says whether this row strictly beat the old record.
To start a fresh search first return the record head to its origin.

## Which rows to read

In the [Duet notation](../duet/README.md), let $c=13+26z$ for
payload $z$, and let $C$ be the smallest power of two strictly greater
than $c$. Write $j$ for the current instruction, $w$ for its tape and
$k=j+|w|$ for the end slot. The following numbers are used in the proof.

$$
Q=64^k,\qquad H=CQ,\qquad R=64H,\qquad
s=\operatorname{launch}(j,w)+64^j.
$$

Read the current instruction at **absolute strobe $R+s$**. We have
$0<s\le H$. Translating by $R$ keeps all the relevant exponents of two
unchanged, so the same blank-record searches work. Rays 7 through 11
give the strobe colour modulo 13. On translation it increases by the
constant $R\bmod 13$, determined by the end slot parity.

As in Duet, stop a pop at the second record of the first consecutive
pair whose colour changes by +1 or −1 modulo 13. This leaves the
heads at the translated delayed row of the surviving suffix.
To test emptiness subtract the translation from the colour and check
for 1 on even slots or 12 on odd ones. To recover the original display
take a fixed delay determined by the two slot parities.

$$
d=(-32(R+64^j))\bmod26.
$$

The upper display has period 26 ticks. Read the head bit on ray 15
at this delay, then the gate on ray 9 one tick later. These are within
the first strobe of any subsequent record search. Complete the rest
of that strobe before measuring the next depth.

## Starting the timer

At relative strobe 1 the absolute clock is $s_0$, the unshifted
initial delayed row. The receiver first scans the tape without
appending, reaching the delayed terminal $(c+1)Q$. Take the fixed
number of extra records from [Duet](../duet/README.md#the-auxiliary-cursor)
to $H$ and five more to $R/2$.

Add one to the timer per strobe from $s_0$ through this whole pass.
On the next record interval from $R/2$ to $R$, subtract one per
strobe. At $R$ the timer is exactly $-s_0$. Add one per strobe until
the timer reaches zero. This selects the first instruction at $R+s_0$.
The controller retains the end slot and the current slot modulo the
table length, with their two parities.

## Moving through a write

To append one bit after a pop let the surviving row be $R+y$.
Let $a$ be the [Bell charge](../../../Rule30/CompassBellCode.lean) for the
end slot and bit. Use $e=0$ on an empty survivor and $e=a+13$
otherwise. Put $M=64(63c-a)-e$. The verified Bell gain is
$\Delta=M Q/64$, and $k>0$.

1. Reread the surviving suffix while adding one to the timer per
   strobe. Take the usual extra records to $R+H$, then six to $2R$.
   The timer now holds $R-y$.
2. On the next record interval from $2R$ to $4R$, subtract one
   during the first $4096C+M$ strobes of each fixed cycle of $8192C$.
   Exactly $Q/64$ cycles elapse, subtracting $R+\Delta$ and leaving
   the timer at $-(y+\Delta)$.
3. Hold the timer for four more record intervals to $64R$. Then
   add one per strobe until the timer reaches zero. This lands at
   $64R+y+\Delta$. It is precisely the new translated delayed row,
   since the next end slot requires $R'=64R$.

Advance the end slot and clear the empty-survivor flag. Repeat for
the remaining appendant bits. An empty appendant requires only the
pop. All movements in time occur simultaneously on all three heads.

## Replay

For rules `1`, empty, empty, empty, mark 1 and input `1`, the initial
one writes a new one. The next marked instruction reads the written
bit. Strobes, ticks and sites below are relative to installation.

| Strobe | Gate tick | Gate site | Head | Gate |
|---:|---:|---:|---|---:|
| 65,537 | 2,097,187 | 2,097,196 | 1 | 0 |
| 4,246,617 | 135,891,769 | 135,891,778 | 1 | 1 |
| 4,250,841 | 136,026,925 | 136,026,934 | Empty | 0 |

The [native replay](../../../tests/native/compass_bell_sync.cpp) made 193,688,016
one-cell observations. Maximum displacements of the record and timer
heads from ray 6 were 64 and 64,640 cells. The raw replay keeps rays
−106 through 149 and the exact periodic extension. It fails if the
probe exits the represented interval. The separate AVX-512 light-cone
runner confirmed the three sampled displays and gate pulses. The
arithmetic model checked 26,160 visits across four tables, inputs
through length seven and three payload choices.

```sh
python3 -m unittest discover -s tests -p test_compass_bell_sync.py
python3 -m research compass_bell_sync --raw --cones
python3 -m research compass_bell_sync --bound 7
```

The visit and tick bounds affect only the finite replay tools.

## Lean proof

[Mark](../../../Rule30/CompassBellSyncMark.lean),
[Depth](../../../Rule30/CompassBellSyncDepth.lean) and
[Record](../../../Rule30/CompassBellSyncRecord.lean) verify the origin, the
signed moves and the synchronized record test.
[Lift](../../../Rule30/CompassBellSyncLift.lean),
[Phase](../../../Rule30/CompassBellSyncPhase.lean) and
[Lead](../../../Rule30/CompassBellSyncLead.lean) prove the translated reads,
gate timing and the pass to the end.
[Timer](../../../Rule30/CompassBellSyncTimer.lean),
[Setup](../../../Rule30/CompassBellSyncSetup.lean) and
[Transfer](../../../Rule30/CompassBellSyncTransfer.lean) prove initial
alignment and the timed append operation.
[Write](../../../Rule30/CompassBellSyncWrite.lean),
[Run](../../../Rule30/CompassBellSyncRun.lean) and
[Visit](../../../Rule30/CompassBellSyncVisit.lean) give the invariant and exact
sampled alarm for every fixed table, payload and input.
