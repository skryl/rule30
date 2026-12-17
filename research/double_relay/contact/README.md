# An X zero test controls a reloading Y adder

[Contact.sim](../../../Rule30/DoubleRelayContactProgram.lean) realizes a
three-label two-counter program on Rule 30 for arbitrary independent
natural X and Y. A finite input lies between blank tails. One
stationary detector checks every tick. A finite observer recovers
the complete configuration at every instruction boundary without
knowing the elapsed time.

| Label | Action |
|---|---|
| test | Decrement X if positive and jump to addY. Otherwise jump to halt. |
| addY | Increment Y and return to test. |
| halt | Stop. |

The first `110001` at physical sites 17 through 22 occurs exactly at
tick 512X+2. The terminal counters are 0 and X+Y. This particular
program always terminates. The key property for further work is that
the physical cell carrying the test result controls the arithmetic
write, which supplies the operands of the next command.

## A counter on each side of the controller

At tick t, ray j means physical site t−512X+j. Initially the
[reloading adder](../joint/README.md) starts with its selector high.
Its controller at rays 0 through 19 is `0xebc9b`, packed from the
least significant bit. The two low bits of Y are on rays −1 and −2.
One western 1 at −4096⌊Y/4⌋−3 encodes the quotient. A 48-site
marker with packed word `0x6606c34737b` starts at ray 20+1024X.
Every other cell is blank.

[The marker](../../../Rule30/DoubleRelayContact.lean) advances 1024 rays west
every 512 ticks. The intervening zero gap represents X. While the
gap is positive the adder completes a full 512-tick cycle, increasing
Y by one and returning its controller exactly. The marker and the
adder meet at the fixed station when X is exhausted.

## How the zero test affects the arithmetic

Write r and y for the current counter values at any test. The test
lasts two ticks. Its positive successor lasts another 510 ticks.

| Relative tick | Observation |
|---:|---|
| 0 | Ray 20 is 1 exactly when r = 0. |
| 2 | Ray 4 marks the exit phase. Ray 20 carries the halt choice. |
| 34 | Rays −1 and −2 hold y+1 modulo 4 if r is positive, or y modulo 4 at zero. |
| 512 | On a positive exit the two writes are the raw operands of the next test. |

The zero-case write is a measurement continuing after the stationary
alarm. [Contact.branch](../../../Rule30/DoubleRelayContactGate.lean) proves
that reversing only ray 20 at the opening reverses both the exit at
+2 and the operation at +34. The proof checks all four Y residues
and both exits, including both intervened cones. This intervention
is a local causal test.

Changing only one of the new digits at +34 on a positive exit has
a stronger property. It retains a legal countdown, the same fixed
alarm date, and a different Y at **every** later instruction boundary.
At test i the four-value interval for Y starts at 4⌊Y/4⌋+i.
Reversing the low write is equivalent to reversing both opening
bits. Reversing the high write corresponds to the opening high bit
alone. In each case use the unique value in the interval with that
residue. [The write proof](../../../Rule30/DoubleRelayContactEdit.lean) and
[the physical edit theorem](../../../Rule30/DoubleRelayContactResult.lean)
track this alternative sum through halt.

## Reading the whole machine

At an instruction boundary, let d be the distance from physical
site 20 to the first 1 at or to its east. The current X is ⌊d/512⌋.
The physical origin of the bank is −d, except that d = 2 identifies
the final collision at origin 2. In that frame, ray 4 distinguishes
test from either exit and ray 20 distinguishes the two exits.
Undo the known two-bit permutation at an exit to obtain y modulo 4.
Divide the westernmost 1's distance from the origin by 1024, rounding
down. This gives the lower end of the four-value interval containing y.

[Contact.trace and Contact.unique](../../../Rule30/DoubleRelayContactRead.lean)
give the observer and uniqueness of every represented state.
The same search bound 1024(X+4⌊Y/4⌋)+7 works throughout.
The high part of Y uses position. The two arithmetic sites are live
binary digits. This construction uses a single transfer direction
and leaves repeated tests of both unbounded counters open.

## Replay

```sh
lake build Rule30.DoubleRelayContactResult
python3 -m unittest discover -s tests -p test_double_relay_contact.py -v
python3 -m research double_relay_contact 4 5
python3 -m research double_relay_contact 4 5 --cycle 1 --edit low
```

The program prints tick, PC, X, Y and the first stationary alarm.
The function `preview(x,y,i,flip=True)` probes the two consequences
of reversing just the live test cell at visit i.
