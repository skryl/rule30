# Simultaneous input sites for the five-state controller

The dense [five-state controller](../five/README.md) can read every
instruction from a designated **positive input bit on the initial row**.
Every other initial cell is constant or a signed copy of a single input.
There is a substantial cost in idle rotations. The construction works
both for a finite word with a stationary alarm and for a stream with no
last instruction.

## The tape

Write `P(k)` for the dense slot number of instruction `k`, starting at
zero. The slot costs 39 ticks and shifts the eight-cell register 18
sites left. Between instructions we perform multiples of five idle
rotations, so the next instruction sees the previous result.

| k | P(k) | input site at tick zero | tick of use | register origin |
|---|-----:|------------------------:|------------:|----------------:|
| 0 | 0 | −1 | 0 | 0 |
| 1 | 6 | −343 | 234 | −108 |
| 2 | 107 | −6,100 | 4,173 | −1,926 |
| 3 | 1,368 | −77,977 | 53,352 | −24,624 |
| 4 | 17,094 | −974,359 | 666,666 | −307,692 |

The register starts at site zero. Its right extension can be blank.
To generate a negative site `i`, find the unique `k` satisfying

```text
−57 P(k+1) ≤ i < −57 P(k).
```

Let `C` be the fixed rotation-only background. On this band make an
isolated mask by inverting a single transposition after `P(k)`
rotations and taking its XOR with `C`. The cell is

```text
C[i] XOR (mask[i] AND input[k]).
```

The mask and source index can be computed before the inputs are
available. Its first site, `−57 P(k)−1`, always has mask 1 and background
0. At the time of use the command reappears at the single physical cell
immediately left of the register. The sparse sites in the table are the
positive copies. Other copies within each band can be numerous.

## Why the bands do not interfere

* The rotation command 140453 regenerates a left profile with a transient
  of 873 sites followed by the recurring period of length 12,238 shifted
  by 92. The 18-cell shield makes changing the first command a one-site
  edit even with an arbitrary future tape.
* A period splits into 58 strips of width 211. Each strip has a checked
  chain of thirteen synchronizing triples. An inverse 13-tick turn moves
  the bound on a finite change by at most 211 cells. Hence any prefix of
  `L` dense slots followed by the fixed profile differs from the profile
  only within the first `939+633L` sites.
* For `g` idle slots with `57(L+g) ≥ 939+711L`, two equal-length
  prefixes followed by the same idle run agree on a band of at least
  `78L` cells just inside their common width. This holds for every
  suffix. Their evolved left tapes agree after `39L` ticks. Left
  permutivity now extends the band of agreement arbitrarily far left.
  Thus changing an earlier instruction cannot change any later band.
  The triangular loader gives independence in the other direction.
* Put `L=P(k)+1`. Start with the least multiple of five idle slots
  satisfying the bound. Add groups of five until the next positive site
  lands on a background zero. A bitwise check over all 12,238 phases
  proves that at most twelve extra groups suffice. The special first
  pause is just five slots by the single-site shield. The result obeys
  `57 P(k+1) ≤ 711 P(k)+5354`, exponential in instruction count.

The Lean files `TwoFeedbackFiveDwell` through `TwoFeedbackFiveFinal`
prove this schedule. `Serial.visit` gives the exact packet and instruction
at every visit on one orbit. `Serial.projected` and `Serial.direct` give
the finite, displaced board with these same signed copies and positive
inputs. `Serial.pulse` supplies the all-time alarm result.

## Two-counter use and limits

`TwoBarringtonLiteral` applies the construction to an arbitrary Boolean
formula. A fixed pin and sign for each initial site implement every
assignment and either requested answer. The finite installation fires
its stationary detector exactly at tick `date(P(count))` when the
answer matches.

`TwoBarringtonStream` instead puts a sequence of formulas on one
trajectory. An inverse script restores register 2 after every question.
At the sampling slot `p=P(Stream.count family h)`, the value of formula
`h` is the raw site `2−18p` at tick `39p`. The two possible packets
are 78 and 178, whose bit 2 distinguishes them.

`TwoBarringtonStreamMachine` fixes even the sequence of questions. The
formula at `h` covers every program size parameter `m≤h` and every
entry label. All wiring and sampling positions are independent of the
program, initial label and counter values. Changing the instance only
changes the values on input pins. `Uniform.sample` says the designated
site is true exactly when `m≤h` and the machine has halted by step `h`.
Thus halting is equivalent both to some positive sample and to all
sufficiently late samples being positive.

This stream uses an **infinite preloaded left tape and designated moving
samples**. It does not give a finite-patch universality proof. There is
a specific obstruction. If two such register programs receive identical
inputs after a known cutoff, equality of their register states is
invariant thereafter, because both commands permute the five states.
With an eventually successful reference, eventual agreement reduces to
one finite register comparison. Moreover the resetting compiler always
realigns at question boundaries. `TwoBarringtonFiniteEdits` proves
`Uniform.distant`, which says the initial rows for a halting and a
nonhalting instance must differ arbitrarily far left.

## Replay and tighter guards

```sh
lake build Rule30.TwoBarringtonFiniteEdits
python3 -m unittest discover -s tests -p test_two_feedback_serial.py
python3 -m research two_feedback_serial 1111
python3 -m research two_feedback_serial --adaptive 1111
```

The Python replay loads one initial cone and follows every physical
tick, including the idle slots. The default schedule is the one proved
in Lean. The optional experimental schedule tracks a moving band of
78 unaffected sites at every inverse 39-tick slot. This lets the
left-permutivity argument be applied one slot at a time. In the
four-input example the adaptive positions are 0, 6, 32 and 173.
The moving-band implementation is tested in Python only.

Measured isolated masks show that the last changed site for a single
transposition after 1,368 rotations is at distance 418,426 from the
origin, about 5.366 times the launch distance 77,977. The fixed
schedule's asymptotic ratio bound is about 12.474. The measurement is
a guide for guard selection. An optimal general spacing remains open.
