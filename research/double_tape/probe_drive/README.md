# A one-cell direction pin and recurring signed arithmetic

An ordinary finite patch between two blank half-lines drives a
three-bit register. At each opening, ray −1 selects the operation.
A zero requests addition of one and a one requests subtraction
of one, modulo eight. At tick t a reading of ray j uses physical
site t+j.

| Mode | Period | Direction at the next opening |
| --- | ---: | --- |
| fast | 256 | retained |
| steady | 1024 | retained |
| alternate | 1024 | reversed |

The controller and register need only rays −6 through 22. Cells
farther west are arbitrary. The two persistent modes continue
at every width on specific unedited trajectories described below.

## An actual early write

One tick after a pin reading, the operation is on both rays
−1 and −2. From rays −3 through −6 read C,D,E,F in order.
The low value is C + 2D. In steady and alternate mode the
high bit is F XOR C XOR D. In fast mode it is F XOR (C AND NOT D).
E is a helper. By tick 3 the actual new C,D already hold the
two low output bits. At the next opening the whole three-bit
result feeds directly into the next operation.

`Ready.drive` permits arbitrary substitutions on the pin at
openings. No other cells are supplied. `Ready.successive` and
`Ready.back` describe the independent autonomous trajectories
without these substitutions. For example, alternate mode with
value 3 and the plus direction runs 3,4,3,4,… on its own.

## The same arithmetic at any precision on a fixed direction

In a persistent mode set the initial value to zero and the lower
exterior to blank. The two seeds differing only at site −1 give
positions +n and −n modulo 8·2^k at opening n, for **every**
precision k on those same trajectories. `row.signed` and
`row.step` check a finite reader. The time and the initial
direction are absent from its arguments. The pin and low
register determine which precomputed address and phase table
to use. Each additional bit needs one physical tap.

These addresses are the rightmost differences after periods
8T,16T,32T,… from the initial row, with T the mode's period.
They descend strictly as in the
[periodic supply construction](../probe_supply/README.md).
`driver` also gives the local carry contacts and transfers on
these rows. The first four taps in steady mode are −9, −10,
−14 and −15 for either direction. Deeper addresses can differ.

### Live zero test

There is a separate test for residue zero that does not decode
the higher digits. Check that the three-bit register reads zero.
On the k-th tap J, starting with index 0, let
q = floor((−7−J)/2). At the opening the value on J must hold
constant through offset q inclusive. If −7−J is odd, also
check that ray J+1 is low at offset q. This last reading
propagates the final uncovered cell. The observation reads
one tap and a possible neighbor, independent of the number
of intervening helper cells. `row.test` proves the conjunction
exactly at multiples of 8·2^k.

Given 0 ≤ A < 8·2^k, `load` installs the natural trajectory
at phase A in plus mode or 8·2^k−A in minus mode. The row has
finite support. `load.subtract` proves that through visit A
the physical residue is A−n and the zero test passes iff n=A.
The register then wraps. Width is a choice of precision and
sets the observer's location and duration.

The one-cell direction change works at arbitrary openings of
the three-bit register. The higher-precision result assumes a
persistent direction throughout the orbit. A later pin edit
may invalidate its phase and address table.

## The short gate inside the construction

The local law also applies to the high pulses on the unmarked
period-101 stock. Let a ray hold h for two updates. Read A,B,C,D
on the four cells immediately below it. After two updates A and B
are unchanged, with

```text
C' = C XOR (h AND (A=B))
D' = D XOR ((h OR A) AND (B=C))
```

For h high, A=B=1 increments the two-bit value C+2D and A=B=0
decrements it. On a long hold, the updated bits are used again
every two ticks. `Drive.unlimited` places any requested number
n of consecutive signed operations into a high window on tap
4n. The same direction recurs every eight spacings of that tap
without a new supply. It makes no assertion that the two data
bits are unchanged in the gaps between windows.

## Reproduce

```sh
lake build Rule30.DoubleTapeProbeDriveStart
make orbit_fast
python3 -B -m unittest discover -s tests -p test_double_tape_probe_drive.py
python3 -B -m research double_tape_probe_drive fast 7 4
python3 -B -m research double_tape_probe_drive alternate 3 4
python3 -B -m research double_tape_probe_drive steady 0 4 --down
```

Lean names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet`
except for the indicated `Drive` result. The replay checks the
physical early writes on full cones, both directions to seven-bit
precision, and a six-bit countdown from seventeen through wrap.
