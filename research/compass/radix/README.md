# A programmed mixed-radix clock on Rule 30

Two initial patches can start with the **same counter values** and
choose different updates at the same tick. A physical peer cell
selects the branch. The same comparison recurs infinitely often at
common dates. The program and counter both live in the Gray records
of [Chime](../chime/README.md). The moving detector uses a fixed empty
header and the same address partition for all programs.

The resulting operation is mixed-radix succession. It gives a
repeatable two-register countdown with any prescribed positive period.
It also gives arbitrarily long chains of physical feedback. A free
choice of later instructions and a stationary halting detector remain
open.

## Two programs on the same numerical input

Read the upper count X and first digit D in the forward direction.
Give the first digit a maximum of either zero or one. The upper digits
have identical programs. Both runs start with X = D = 0.

| Tick | First maximum | Input rank | X,D | Addresses | Next X,D | Return |
| ---: | ---: | ---: | --- | --- | --- | ---: |
| 0 | 0 | 4 | 0,0 | 0,1,3 | 1,0 | 16,608 |
| 0 | 1 | 6 | 0,0 | 0 | 0,1 | 1,056 |
| 49,664 | 0 | 20 | 2,0 | 0,1,3,5 | 3,0 | 132,320 |
| 49,664 | 1 | 22 | 2,0 | 0 | 2,1 | 50,720 |

At tick 480, site 464 is one for the first program and zero for
the second. In general the two rows at a comparison have ranks
8h+4 and 8h+6 for the same even upper rank h. Their first scan
stops agree. If T is the date of this comparison, the two readings
at tick T+480, site T+464 choose between carrying into X and
incrementing D. The next comparison comes at X+2, after two
commands on one side and four on the other. The recurrence works
with any common upper program and any even upper rank.

## Digit storage and decisions

Starting at address zero, reserve blocks with 2, 3, 4, … active
positions and one extra position after each block. Visit the zero
bits of the binary rank in increasing order. Each address j comes
from the moving Rule 30 scan. At a reserved position continue.
At an active position continue if the peer reading is one.
The peer is the single cell on tap j+2 at 9 or 15 blocks of
P·2^j ticks, depending on the existing board calibration.
It displays Gray record j+1. The last address is the only Gray
record changed on return. The outward and return times are as in
[Sweep](../sweep/README.md).

In a block of width w, the program chooses a maximum m from 0
through w. Read from low to high, the w+1 Gray records are

```text
1^k  0^(m+1−k)  1^(w−m)
```

The last zero gives m. The binary bit at that zero determines the
orientation. When it is zero, the digit d equals k. When it is one,
d equals m−k. Below capacity the target within the block is d in
the first orientation and m−d−1 in the second. At capacity the
search passes the whole block. The higher write reverses the
orientation without modifying the Gray field, so the digit becomes
zero. Every later unspecified block uses m = w.

For the first i blocks let M be the product of the radices m+1.
At count c let X = ⌊c/M⌋ and Y = M−1−(c mod M). The address
trace reaches block i or higher exactly when Y = 0.

* If Y is positive, decrement it and leave X alone.
* If Y is zero, increment X and reload Y with M−1.

Any desired maximum b works by setting b leading maxima to zero
and the next one to b. The remaining sequence of maxima can be
chosen independently. This encoding favors a simple existence
proof and uses more space than a shorter factorization.

## A written bit used by a later decision

Every finite program has arbitrarily large blocks with descending
runs of consecutive active addresses. Consecutive writes within
one such run are separated by exactly M commands, with all
intervening writes below that block. The first output is later
the physical peer input at the next lower address. Changing just
that output preserves all intervening traces and forces a promotion
at the later decision.

With default maxima and initial count 14, rank 210, the first
command visits 0,2,3,5. Its output zero appears at tick 59,808,
site 59,779. Commands at ticks 93,024 and 95,104 target addresses 1 and 0
respectively. At tick 96,160 the next command starts.
It reads the earlier output on tap 6 at tick 103,840, site 103,811
and finishes at 112,576. In a separate comparison flip just the
displayed bit after tick 59,808. The later peer becomes one and
there is no return through 128,992. The comparison makes no claim
about the later contents of that edited row.

## Scope

Different stored maxima give disjoint **return rows**, even
allowing different numbers of commands. This evades the particular
return-rank coalescence in [Trit](../trit/README.md). The continuous
moving-frame orbits still come from the same fixed header.
In the paired example the second row is always 98P ticks ahead
of the first in moving coordinates. A fixed moving-row observation
at every tick still has the obstruction in Trit. The prefix program
changes the arithmetic clock. It supplies no unbounded instruction
interpreter.

## Checks

```sh
make orbit_fast
python3 -m research compass_radix --program 0 --steps 3
python3 -m research compass_radix --program 1 --steps 6
python3 -m research compass_radix --steps 48
python3 -m research compass_radix --compare
python3 -m unittest tests.python.compass.test_compass_radix
lake build Rule30.CompassRadixEncoding
```

The 48-command replay reaches rank 1,280 at tick 7,643,136.
The observer receives neither the rank nor the program. Separate
arithmetic checks follow each detected event. The orbit backend
checks the accumulated raw measurements, and the unit tests
include complete finite patches on zero tails.

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Radix`.

| Proof area | Main results |
| --- | --- |
| [Guard](../../../Rule30/CompassRadixGuard.lean), [Signal](../../../Rule30/CompassRadixSignal.lean), [Trace](../../../Rule30/CompassRadixTrace.lean) | `change`, `Panel.stage`, `Panel.exactTrace` |
| [Block](../../../Rule30/CompassRadixBlock.lean), [Transition](../../../Rule30/CompassRadixTransition.lean), [Counter](../../../Rule30/CompassRadixCounter.lean) | `advance`, `overflow`, `counter` |
| [Read](../../../Rule30/CompassRadixRead.lean), [Registers](../../../Rule30/CompassRadixRegisters.lean), [Program](../../../Rule30/CompassRadixProgram.lean) | `retained`, `recover`, `instruction`, `cycle` |
| [Branch](../../../Rule30/CompassRadixBranch.lean), [Sync](../../../Rule30/CompassRadixSync.lean), [Fixed](../../../Rule30/CompassRadixFixed.lean) | `Panel.branch`, `Panel.synchronized`, `Panel.shifted`, `fixedBranch` |
| [Cadence](../../../Rule30/CompassRadixCadence.lean), [Chain](../../../Rule30/CompassRadixChain.lean), [Feedback](../../../Rule30/CompassRadixFeedback.lean), [Edit](../../../Rule30/CompassRadixEdit.lean) | `projected`, `chains`, `Panel.unbounded`, `Panel.intact`, `Panel.denied` |
| [Encoding](../../../Rule30/CompassRadixEncoding.lean) | `prepared`, `loop`, `disjoint`, `install` |
