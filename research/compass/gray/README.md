# A written bit selects a record in the other word

Choose independent nonnegative words X and Y of any finite size.
Each command toggles **one bit in one word**. Every other logical
bit survives. Both words reach arbitrarily large values on the same
Rule 30 orbit. The selector reaches arbitrarily distant addresses.

Number the records X₀, Y₀, X₁, Y₁, …, taking the least significant
bits first. If record j is selected, its new bit later controls a
write at j+1 in the opposite word. At that visit the bit has returned
literally as the decision to stop or continue. Changing one cell
after the first write reverses that decision.

This is a specific sequence of updates. The interleaved records are
the reflected binary Gray code of one rank. The rank advances by one
at every command. Both words are freely set at installation and the
unselected word survives each command, but there is no separate
instruction pointer. There is no stationary halt detector or
universality claim.

## Example

```sh
python3 -m research compass_gray 0 0 --steps 16 --data 10
python3 -m research compass_gray 2 0 --compare --data 10
python3 -m research compass_gray 3 0 --compare --data 10
python3 -m unittest tests.python.compass.test_compass_gray
lake build Rule30.CompassGrayEncoding
```

The payload `10` is stored separately and survives every command.

| Tick | X | Y | Selected | Next X | Next Y |
| ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 0 | X₀ | 1 | 0 |
| 448 | 1 | 0 | Y₀ | 1 | 1 |
| 1,152 | 1 | 1 | X₀ | 0 | 1 |
| 2,112 | 0 | 1 | X₁ | 2 | 1 |
| 3,328 | 2 | 1 | X₀ | 3 | 1 |
| 4,800 | 3 | 1 | Y₀ | 3 | 0 |
| 6,528 | 3 | 0 | X₀ | 2 | 0 |
| 8,512 | 2 | 0 | Y₁ | 2 | 2 |

At tick zero the new X₀ is one, so the following command toggles Y₀.
At tick 1,152 the new X₀ is zero. The next command passes Y₀ and
selects X₁. This distinction is present at the physical receiver.

The second example starts separately at X = 2 and Y = 0. Its first
command writes Y₁. Changing site −11 at tick 1 after this write
changes which branch the next visit takes 25,088 ticks from the
start. The ordinary scan stops at X₂. The edited scan goes farther.
The third example changes site zero at tick 1 and reverses a
pass into a stop at Y₀ on the visit at tick 1,984. The comparisons
make no assumption that the edited row encodes a valid word pair.

## The address and the register law

Write G for the number whose bits are the interleaved records. There
is a unique n with G = n XOR (n shifted right by one). At rank n the
first zero bit of n is the address k. The scan visits j = 0 through
k. It passes every earlier address. In n+1 the bits of n through k
have all changed. Therefore each XOR of consecutive bits is unchanged
except at k. This gives the one-record transition.

Suppose j is selected at rank n. Put m = n + 2^j. The next visit to j
is at m. At that time the new record j is present and record j+1
still has its original value. All records except j and its predecessor,
if it exists, have returned to their original values. Commands between
these visits can change lower records. The operation at m gives

```text
record(j+1, m+1) = record(j+1, n) XOR record(j, n+1).
```

If the new bit is zero the scan continues to a more distant target.
Both Boolean operands are independent. For each j, all four initial
settings of records j and j+1 occur with every record from j+3 up
fixed. The bit at j+2 can vary. All four transfers also occur
arbitrarily late on every installed trajectory.

## What is physically written

The row uses the [nested countdown](../tally/README.md) at width zero,
always at the start of a full countdown. For a payload of k bits the
period factor P is 16 times 2^max(1,k). One command lasts P(4n+7)
ordinary ticks. The clock specifies observations. There is no editing
or resupply between commands.

Use ray coordinates, so ray r is physical site t+r after t ticks.
Let R(j) denote the countdown tap at address j. At a visited record
j the following quantities can be read on one row.

* S at R(j) is one for a stop and zero for a pass.
* The receiving bit V is at R(j+1).
* Another copy of S is at a fixed position Z strictly above the
  receiver and at or below R(j). Its location can coincide with R(j).

To find Z, use a reference selection at n = 2^j−1. Take the nearest
one above the receiver. At every selection the entire interval above
the receiver is the same as in the reference. On a pass that
interval up to the incoming marker is blank. Thus at delay D, half
the distance to Z rounded up, the physical receiving cell contains
V XOR S. This holds for both values of V and finishes within the
command. Replacing just Z and Z+1 by the opposite decision reverses
the result.

Let C be the receiving bit on the reference row. The old logical bit
equals V XOR (C AND S). The new one equals the physical result XOR
the same correction. At the next visit the receiving cell contains
the physical result XOR C. This readback rule is valid for either
replacement of that result, including arbitrary lower payload.

After a selected write the next visit passes j. The correction then
vanishes, so this cell directly contains the new logical bit. It is
the stop bit of j+1. Its value selects an XOR on an adjacent cell
one tick later. A separate conditional XOR updates the data for j+1.
The one-cell comparison proves reversal of the stop decision and
the adjacent XOR action. The full word update is proved on ordinary
trajectories.

## Verification

The namespace is `Rule30.Rotor.Front.Pair.Compass.Gray`. The input
packs each word least significant bit first with a leading 1 on each
bit and a final 0, followed by the separate arbitrary payload.
Both exteriors are fixed zero periods. The decoder takes the payload
length and a finite observation radius. It recovers the whole payload
and both words without their initial contents.

| Modules | Main results |
| --- | --- |
| [Words](../../../Rule30/CompassGrayWords.lean) and [Select](../../../Rule30/CompassGraySelect.lean) | `atRank`, `rankAt`, `step`, `retained` |
| [Tap](../../../Rule30/CompassGrayTap.lean) and [Wire](../../../Rule30/CompassGrayWire.lean) | `Panel.address`, `data`, `line`, `timely` |
| [Write](../../../Rule30/CompassGrayWrite.lean) and [Feedback](../../../Rule30/CompassGrayFeedback.lean) | `Panel.action`, `handoff`, `restoredInterval`, `target`, `independent`, `Panel.use` |
| [Branch](../../../Rule30/CompassGrayBranch.lean) and [Encoding](../../../Rule30/CompassGrayEncoding.lean) | `Panel.opposite`, `unbounded`, `transition`, `live`, `prepare`, `loop` |

The [replay](compass_gray.py) checks each visited XOR, handoff,
decoded update and retained header. The [tests](../../../tests/python/compass/test_compass_gray.py)
also cover the two-cell and one-cell comparisons and full small patch
transitions. Native AVX-512 replay of 128 commands from X = Y = 0
with payload `0` covered 255 receiving operations through address
seven. The finite replays are separate from the proofs.
