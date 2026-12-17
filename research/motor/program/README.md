# A 13-cell program with a one-site answer

Choose any Boolean function of three inputs. Write its program at
sites 259–271 and the three input bits at 273–275. The
[growing controller](../loop/README.md) makes eighteen complete returns.
At tick 396 one of its memory cells contains the answer. A one makes
[site zero](../../quick_library/steer_signal/README.md) signal for the first time
at tick **847**. A zero keeps it silent forever.

[Lean proves both outcomes](../../../Rule30/MotorProgram.lean) for all 256
functions, all eight inputs to each function and any finite suffix
starting at site 848. The detector checks every triple of readings
at times t, t + 1 and t + 11 for `1, 0, 0`. It receives no program,
input or timing information.

The [second layout](#use-the-programmed-result-in-another-operation)
lets a programmed binary operation feed a second gate while retaining
both operands of that gate. The same initial NAND can guard either layout.

## Try a function

Number the rows of the truth table from 0 through 7. Input J selects
bit J of an eight-bit mask. Write J and the program P low bit first.

| Function | Mask | Program P |
|---|---:|---:|
| Always zero | `0x00` | `0x12f` |
| Odd parity | `0x96` | `0x12d9` |
| Select bit 0 or bit 1 according to bit 2 | `0xca` | `0x56d` |
| Always one | `0xff` | `0x011` |

```sh
python3 -m research motor_program 0x96 --diagnostics
python3 -m research motor_program 0xca --suffix 0x5a3
python3 -m research motor_program --search
```

The [compiler](motor_program.py) uses a table indexed only by the
mask. The search command reconstructs the table in ascending program
order. It finds all functions by P = 7,571. For each input the
candidate has to complete the prescribed eighteen returns and leave
one of three specified 22-bit prefixes. The replay then checks the
actual signal on the physical orbit.

## Follow a result

Use the usual period-137 plate, head at 19 and frame at 49. Put this
payload at site 111, with zeros above the last one. The suffix u is
any natural number.

```text
0x4bb2da2a27 + 2^84 × 0x406 + 2^148 × P + 2^162 × J + 2^165 + 2^737 × u
```

| Tick | Physical cell or event |
|---:|---|
| 385 | Site 169 holds the answer. |
| 396 | The full controller is back at 55. Sites 162 and 163 hold the complement and site 164 holds the answer. |
| 418 | The next reset fails for both possible answers. |
| 550 | Site 95 directs the reader to turn exactly on a one. |
| 836, 837, 847 | On a one, site zero reads 1, 0, 0. No earlier window matches. |

Each of the eighteen returns adds twenty sites to the occupied
payload. The complete launch payload remains mathematically
recoverable at the last reset. In a separate experiment, flipping
only site 164 after tick 396 prevents every positive signal. This
also holds for windows that straddle the intervention. The ordinary
program has no edits.

## Guard the lookup with a computed bit

The same row supports three more literal inputs. Replace the ones
at 111, 112 and 139 by A, B and C. At the first complete return,
**site 128 at tick 22 holds NAND(A, B, C)**. Only a zero there
allows eleven consecutive complete returns. The first stage works
even if every site from 259 onward contains arbitrary finite data.

| Control A + 2B + 4C | Complete resets before failure | Escape certified by pass |
|---:|---:|---:|
| 0 | 10 | 31 |
| 1 | 5 | 21 |
| 2 | 3 | 17 |
| 3 | 4 | 19 |
| 4 | 7 | 25 |
| 5 | 6 | 24 |
| 6 | 3 | 17 |
| 7 | At least 12 | Depends on the upper word |
| 7 with only site 128 flipped at tick 22 | 4 | 20 |

With a compiled upper word, the unrestricted run therefore computes
`A AND B AND C AND f(J)`. All six inputs are independent. The alarm
first completes at tick 847 for a one and stays silent forever for
a zero. In the separate intervention on control 7 the same detector
never fires, including across the flip.

```sh
python3 -m research motor_program 0xff --control 0
python3 -m research motor_program 0x96 --control 7 --diagnostics
```

The [guard proof](../../../Rule30/MotorProgramControl.lean) uses a
[variable prefix length](../../../Rule30/MotorProgramPrefix.lean). With 210
known bits, a flat charge of twelve bits per pass would run out in
eighteen passes. Each pass instead checks two single ticks and three
blocks of three ticks using the verified [packet table](../../../Rule30/Packet.lean).
Even the longest closed path retains fourteen known bits at pass 31,
enough to prove permanent escape from its low two bits.

## Use the programmed result in another operation

Choose any of the 16 binary functions f. Two input cells at 275 and
278 encode the low and high bits of J. A third independent bit D
at 267 serves as memory. With the NAND guard open, this is the
uninterrupted computation.

| Tick | Site | Value |
|---:|---:|---|
| 385 | 155 | F = f(J) |
| 396 | 148 | F |
| 396 | 164 | F AND D |
| 396 | 173 | NOT D |
| 847 | 0 | First completed signal if F AND D is one |

**The first result controls the second.** In a separate run, flip
only site 155 at tick 385. Site 148 then holds NOT F and site 164
holds (NOT F) AND D. Site 173 still holds NOT D. If D is set, the
flip exchanges a first alarm at tick 847 with permanent silence in
either direction. With D clear, both runs are silent forever. The
whole controller returns at tick 396 in all cases.

The [cascade theorem](../../../Rule30/MotorProgramCascade.lean) proves this
for every binary table and all eight assignments to J and D. It also
connects the original NAND guard. With all six inputs free, the
uninterrupted alarm computes `A AND B AND C AND f(J) AND D`.

Use the low four bits of the mask as the table for J. The following
commands run XOR, guarded NAND and the separate compiler search.

```sh
python3 -m research motor_program 0x6 --cascade --diagnostics
python3 -m research motor_program 0x7 --cascade --control 0
python3 -m research motor_program --cascade --search
```

This layout replaces the original program and operand fields above
site 258. Start the following word at 259. The 25-cell field has
22 program positions and three literal inputs.

```text
code[f] + 2^8 × D + 2^16 × (J mod 2) + 2^19 × floor(J/2) + 2^589 × u
```

The search uses six selected low twelve-bit prefixes and tries all
eleven remaining program bits, keeping the first complete solution
per function. It requires both the original and the edited launches
to pass the arithmetic checks. Lean checks the [field layout](../../../Rule30/MotorProgramCascadeData.lean)
and [table](../../../Rule30/MotorProgramCascadeTable.lean) independently. The
[orbit proof](../../../Rule30/MotorProgramCascadeOrbit.lean) verifies the
two gates and the full return. The [alarm proof](../../../Rule30/MotorProgramCascadeSignal.lean)
covers all time, including windows across the intervention.

## Verification

```sh
lake build Rule30.MotorProgramCascade
python3 -m unittest discover -s tests -p test_motor_program.py
```

* [Encoding](../../../Rule30/MotorProgramData.lean) separates the program,
  input and suffix. [Packed lanes](../../../Rule30/MotorProgramLanes.lean)
  evaluate one input for all masks in parallel. An eleven-tick pass
  requires twelve extra bits of the preceding word.
* The [certificate](../../../Rule30/MotorProgramTable.lean) checks the bytes
  `05` on returns 1 and 8 and `35` on every other return. The
  [orbit proof](../../../Rule30/MotorProgramOrbit.lean) verifies the whole
  infinite row at each return and both copies of the answer.
* At tick 539 the [remaining light cone](../../../Rule30/MotorProgramSignal.lean)
  needs 211 bits of the word after the head. The initial 799 known
  bits supply exactly 211 after 49 passes. The low seven bits are
  83 on a true answer and 86 on a false one. The latter has residue
  2 modulo 4, so the reader stays eastbound forever.
* [Tests](../../../tests/python/motor/test_motor_program.py) replay all 2,048 launches
  and all 2,048 one-cell diagnostics. The [alarm proof](../../../Rule30/MotorProgram.lean)
  establishes permanent silence beyond the finite test horizon.

Both layouts are bounded. The three-gate path can retain and reuse a
programmed answer, but its nineteenth complete reset fails. An open
problem is to make a result select another instruction on the same
growing storage, repeatedly and without a preset bound.
