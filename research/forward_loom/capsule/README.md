# Capsule

One uninterrupted raw Queue writes **11** and keeps growing.
On the very tick of the first append, **111111** appears for the
first time at six consecutive fixed sites. The first and last
of those six sites are the two generated data taps. The packet
leaves the write area 72 ticks later. A stationary oscillator
then loses its period of 13 at site 0.

With the same history through the preceding tick, **all 63 other
six-site assignments** destroy every complete moving parse starting
with 11 and leave the oscillator intact forever. There is a second
test in which the replacement really is a valid complete Queue
parse. Of the four possible two-bit tapes only 11 sends.

## A reserved word on a growing run

The cyclic program has one phase, marked, with appendant 11.
The input is one bit. A zero drains at tick 6. A one performs a
marked command and leaves 11 at tick 866. Every subsequent
command appends two ones while consuming one. The same physical
row, clock and raw table support the full trajectory. After k
commands the address is 3k and the entire tape consists of k+1
ones. This remains true after the alarm has sounded.

This experiment detects the **marked write**. The growing branch
never reaches empty tape. The new pair is reserved on this input
family. This does not implement the general Siren compiler. The
source has only one possible first command time, and the fixed
profile was designed for that time. An arbitrarily late first
write chosen by the computation remains open.

## Layout

Take n ≥ 0. Add 533n to the site numbers in this table. The
oscillator stays at site 0.

| Tick | Site | Observation on input 1 |
| ---: | ---: | --- |
| 0 | 6260 | input writer, tap 1 |
| 1 | 6264, 6265 | two raw appendant bits |
| 866 | 7114 through 7119 | literal 111111, taps 7 and 4 at the ends |
| 938 | 7094 through 7109 | Canal packet, packed 0xadb |

At time zero keep the 533-cell medium through site 533n.
Use the 6264-bit `seed` in increasing site order and least
significant bit first. Then use zeros forever. For input zero,
clear only the writer. Neither run receives further instructions.

The two-tick fast clock reads a singleton at address zero.
Launch ages are 7 for one and 5 for zero. The first positive
successor has age 440, giving the unique delay of 433 strobes.
The full parser first accepts 11 at address three on that strobe.
The six fixed cells go high together on the same ordinary tick.
Watching the **moving** data cells alone would allow accidental
contacts. Even the full parser accepts 11 at strobe 435 on the
negative orbit after the genuine Queue has already stopped.

## Receiver and interventions

The packet crosses 173 + 13n stations in 129 ticks each. The
first broken beat occurs at **23256 + 1677n**. The expected 0011
at sites −3 through 0 is then 0010. This is also the first third
consecutive low at site 0, and its first low nine ticks after
another low. The trajectory is monitored continuously. The
observer interpreting Queue launches is external. The alarm
does not consult it.

Each intervention uses a separate copy of the positive orbit.

* Changing either raw appendant bit or both at tick 1 gives
  001010 in increasing site order at the six sites on tick 866.
  All three keep the oscillator intact forever.
* Replacing the six cells at tick 866 with any assignment except
  all ones gives an invariant lock after 35 ticks. These cells
  include four internal sites in addition to the generated taps.
* Replacing just the complete comparison band at tick 866 makes
  the same clock parse 00, 01, 10 or 11 at address three. The
  band runs from site 7105 through 7128. The first three options
  permanently silence the receiver. The fourth leaves the orbit
  unchanged.

## Verification

Import `Rule30.ForwardLoomCapsuleResult`. In
`Rule30.ForwardLoom.Capsule`, see `command`, `growing`, `fresh`,
`appendTime`, `falseEcho`, `aligned`, `send`, `report`, `never`,
`intrinsic`, `rawVeto`, `slice`, `same`, `value`, `controls`,
`exterior` and `full`.

The Python replay evolves the packed cells directly and checks
the fixed face every tick through the indicated horizon. The
all-time exclusions use the Lean invariant proofs.

~~~sh
lake build Rule30.ForwardLoomCapsuleResult
python -m research forward_loom_capsule 1
python -m research forward_loom_capsule 0
python -m research forward_loom_capsule 1 --contact 62
python -m research forward_loom_capsule 1 --pair 10
python -m unittest discover -s tests -p 'test_forward_loom_capsule.py'
~~~
