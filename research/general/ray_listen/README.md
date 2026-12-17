# A single moving cell reads a whole register

Start Rule 30 with any nonempty finite patch on blank tails. For every
width m ≥ 2, the first m digits of the [carry register](../../transit/front/README.md)
can be recovered by watching **one moving cell** for 2ᵐ ticks. Start
at any tick, with no change of seed or reset. Each width uses one
observation address for every possible word. The decoder uses the
known reference orbit and runs outside the automaton.

There is also an operation **inside Rule 30**. A second moving cell
stores two bits at consecutive ticks. Each visit exchanges the bits
and can complement either one or both. The next visit uses the result.
At sufficiently high levels any of the fifteen possible ordered pairs
of instructions occurs with any input pair, repeatedly, and with any
finite word on higher levels. A sixteenth pair is impossible, even
with arbitrary initial data and unlimited time.

## One read

```sh
make orbit_fast
python3 -m research ray_listen 10110 --diagnostic --crossing
python3 -m unittest discover -s tests -p test_ray_listen.py
lake build Rule30.RayListenTape
```

Call site j+t at tick t ray j. For a single live cell at zero, the
first five carry rays are −1, −3, −4, −6 and −7. The word 10110
in this order occurs at phase 21 of a 32-tick cycle. Keep the row
at this phase from ray −7 to the right. Put zeros to its left.
At ray −8 the 33 observations from tick 0 through tick 32 are

    010101010101111010001011001010100

The changes between neighboring samples identify phase 21, hence
10110. The same procedure works if the cells to the left start in
any other state. The initial value of the observed cell only chooses
whether the whole trace is complemented.

## What the receiver learns

Use j for the last retained carry ray and p = 2ᵐ⁻¹ for the half-period.
The five consecutive rays j−2 through j+2 have the following roles.

| W | Z | Y | A | B |
| --- | --- | --- | --- | --- |
| Exchange | Receiver | Visit when zero | Data | Timing with A |

Under delay p, Y complements and everything to its right repeats.
Put E(t) = Z(t) XOR Z(t+1). The Rule 30 update in ray coordinates
gives E(t) = Y(t) OR A(t). The two halves of the cycle give

    A(t) = E(t) AND E(t+p).

When A is zero the receiver sees Y directly. When A is one, Y
complements on the next tick. There is a zero of A in every p-tick
interval, since p consecutive complements would leave Y unchanged.
Work backwards from such a zero to recover both columns for all time.
The two columns determine the action of the source on every possible
common receiver placed to its left.

This gives an exact comparison for **any two sources** with the
stated return and complement property for the same positive even p.
Agreement of the 2p changes at a single receiver is equivalent to
agreement of every left-hand cell at every future tick under every
common preparation. Any distinguishable pair gives different raw
readings within 2p ticks with just one fixed preparation.
[The proof](../../../Rule30/RayListenPower.lean) puts no bound on the left
receiver. For a known carry source the 2p phases are all different.
The [phase decoder](../../../Rule30/RayListenPhase.lean) recovers every
m-bit word both on installations and on the original running orbit.

## The exchange

A visit is any tick t with Y low. The next visit is at u = t+1+n,
where n counts the intervening high ticks. Every visit has a successor
within p+1 ticks. At the visit the raw cells become

    Z(t+1) = Z(t) XOR A(t)
    W(t+1) = W(t) XOR Z(t).

Each intervening high tick complements both cells. At u the new
value of Z supplies the next W update. In a separate comparison,
reversing just Z at t+1 leaves Y and the visit times unchanged.
W agrees through u and differs at u+1.
[This holds at every visit](../../../Rule30/RayListenUse.lean), including
consecutive visits.

Take S = W(t) and U = W(t+1). At the next visit the corresponding
raw values are

    W(u)   = U XOR (n mod 2)
    W(u+1) = S XOR A(t).

The second equation cancels both the previous Z and the delay. Even
if changing the operand changes the time of the next visit, the new
second bit changes with it whenever S stays fixed. The two observations
overlap on consecutive visits. In that case the shared value simply
passes through.

Write the instruction as two bits, A followed by the parity of n.

| Instruction | Next pair | Shortest delay n | Example tick t | Next visit u |
| --- | --- | ---: | ---: | ---: |
| 00 | U, S | 0 | 6 | 7 |
| 01 | NOT U, S | 1 | 7 | 9 |
| 10 | U, NOT S | 2 | 3 | 6 |
| 11 | NOT U, NOT S | 1 | 9 | 11 |

These observations use the single live cell at zero, with j = −7.
At tick 7 the pair 10 becomes 11 at tick 9, then 00 at tick 11.
At tick 15 a longer delay of four high ticks also gives instruction 10.

## The missing pair

Two **10** instructions can never be consecutive. Call a tick active
if A OR B is one. An instruction 10 has A high and a positive even
delay. It starts on an active tick with the next tick inactive. The
only pair that can do this is A,B = 11. Just before the next visit,
an inactive tick is followed by an active tick. [The local rule](../../../Rule30/RayListenLimit.lean)
prevents 11 immediately after that transition.

Every individual instruction does occur at every positive carry level
with j+16 at or before the leftmost initial one. For three instructions
the input pairs 00, 01 and 10 suffice. The fourth needs an even positive
distance between successive active ticks. If all these distances were
odd then Y on active ticks would follow tick parity. But after p ticks
the active pattern repeats and Y complements, contradicting even p.
[The delay proof](../../../Rule30/RayListenGap.lean) and the
[mask theorem](../../../Rule30/RayListenMasks.lean) also give infinitely many
visits with any prescribed finite word on the higher carry rays.

## Every other pair

For the stronger two-instruction result take the W ray at least 196,608
cells before the initial left edge. The [synchronized strip](../../../Rule30/TransitSync.lean)
behind the edge supplies all 15 ordered instruction pairs for all 4
initial states even at the shortest delays in the table. The
[packed check](../../../Rule30/RayListenPacked.lean) covers the 32 possible
diagonals modulo the strip period. The [crossing proof](../../../Rule30/RayListenCross.lean)
connects each match to ordinary sites and ticks on any row with a
leftmost one. The right half can be arbitrary.

For a finite seed, take j at carry level i ≥ 1, far enough to meet
this distance requirement. Every one of the 60 cases repeats at
interval 2ⁱ⁺³. At any chosen offset relative to these repetitions the
carry levels from i+3 onwards assume every finite word. The map on
these higher digits between two offsets is invertible on every
prefix. [The tape proof](../../../Rule30/RayListenTape.lean) gives an explicit
inverse. Each output digit is the old digit XOR a function of lower
digits. This permits recovery even though higher raw cells can change.

The [independent replay](ray_listen.py) with a single live cell
at zero finds all 1,920 cases using the first 3,646 cells behind
the edge. The [tests](../../../tests/python/general/test_ray_listen.py) also check common
receiver preparations and separate one-cell interventions.

The observations identify operations in an existing trajectory.
A program cannot freely request the masks. In this moving frame
information flows from larger to smaller ray coordinates, so neither
W nor Z can alter the source that determines the next visit.
Feeding a result into a later choice of address remains open.
