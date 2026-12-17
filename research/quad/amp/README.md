# A growing archive of paired writes

One finite seed runs an infinite sequence of data-dependent writes. Every
eight ticks the next station receives the literal value written to one of
the preceding data rays, combined with a local mask. At a sparse sequence
of times, **all the records collected so far perform the two successive
writes together**. The number of such records on a single orbit is
unbounded. Arbitrary data can be assigned to any finite initial segment
of this archive.

The records recur at the same phases with the same values. The command
update is a parity computation. A general machine still needs a way to
change retained data from one visit to another under autonomous control.

## How a write supplies the next address

At tick `t`, ray `j` means site `j+t`. In this frame Rule 30 acts by

```text
H(x)[j] = x[j] XOR (x[j+1] OR x[j+2]).
```

A station has a command `Q` at ray `j` and two data bits `D,E` at
`j-2,j-4`. The packet has a mask `Z` at `j-14`. A copy of `D` at
`j-3` and a zero at `j-1` implement the two-way choice.

| Tick relative to launch | Operation |
|---|---|
| 0 | Read `Q,D,E`. |
| 2 | Write `D' = D XOR NOT Q` and `E' = E XOR Q`. Exactly one is complemented. |
| 3 | When `Q=0`, the written `D'` enters an XOR at `j-3`. |
| 8 | The next marker arrives at `j-14` with `Q' = E' XOR Z`. |
| 10 | The receiver complements its own `D` or `E` according to `Q'`. |

For example, a packet `010` with `Q=1` writes zero to `E`. The next
packet selects its first member. Changing that literal zero to one at
tick two reverses the next choice. It also reverses every later choice
along the advancing sequence while leaving the later input packets intact.

The five-bit marker, packed from ray `j` upwards with the lowest ray
in the low bit, can be 2, 3, 6, 7, 18 or 19. The command is its low bit.
The fourteen-bit packet below it is one of 256, 1280, 6182 or 7846 for
`DE=00,01,10,11` respectively, plus `Z`. A 21-ray cone suffices to
derive the next marker, including all four assignments of replacements
to the two written bits. A second check proves that the two rays just
below the new marker are independent of the command and of those
replacements. Locality handles every ray farther down.

## A fixed supply and finite programs

The launch at stage `k` occurs at tick `8k` on ray `-14k`, hence
at physical site `-6k`. The machine scans left. Beyond the supplied
program it continues with `010` forever, alternating the chosen member
every eight ticks. The initial row is zero above ray 1. Below
`-506 - 414 L`, where `L` is the program length, it has the same
absolute period-46 background for every program and either initial
command. Its bit at site `i` is bit `i mod 46` of `0x28ff887652c`.

The encoder works backwards from the standard supply. Since each
diagonal update is XOR with a function of the next two higher bits,
the lower half-line has a unique inverse given the upper input. The
inverse scan for each tick synchronizes within one wall period.
The command independence above makes the same packet preparation
work for both branches. After the initial encoding every tick is
ordinary Rule 30.

## Reusing old records while adding new ones

Select stages and epochs by

```text
A(0)   = 0
A(n+1) = A(n) + 2^(14 A(n) + 13)
T(n)   = 8 A(n)
B(n)   = -14 A(n).
```

At `T(m)`, every record `i ≤ m` has its marker and packet back at
`B(i)`. After eight more ticks the four data rays of each receiver
are present too. At `T(m)+10` each of the second pairs has undergone
the write selected by its preceding record. The first two epochs are
ticks 0 and 65,536. Later gaps grow extremely quickly.

The proof starts with a 32-tick return on the nine highest occupied
rays and the blank tail. Each additional ray costs at most one doubling
of the period. Thus the interval from `T(n)` to `T(n+1)` restores
everything from `B(n)-18` upwards. This covers both pairs. The same
argument repeats arbitrarily long prefixes of the original computation
on the same rays. For example, the run ending at record `i` is replayed
starting at `T(m)-T(i)` for every `m ≥ i`.

The Lean encoder `layout` scatters a finite list of arbitrary `D,E,Z`
records onto the selected stages, inserting command-preserving packets
between them. Each record then receives the preceding archived write
combined with its mask, including during the later replays. The memory
cost of that sparse encoding makes large examples impractical.

## What changing a cell tests

The following are separate diagnostic runs. They establish that the
actual written cells are usable and that the prepared data survive the
tested changes.

* Change a written `E'` at any stage of a replay. Every later choice
  up to the replay endpoint reverses. All intervening packets retain
  their operands.
* At `T(n)+2`, independently replace both written bits at every
  archived pair. Every replacement returns at `T(m)+2` for every
  `m ≥ n`. Each second member is used again to choose its receiver
  write. The change to the newest second member determines whether
  all newly reached choices reverse.
* Change the incoming command or the stored `E` at the newest record
  before its write. For `D=0` each change needs one ray. For `D=1`
  the `E` edit also changes two code bits. The altered record remains a
  legal station forever, earlier stations retain their behavior, and the
  parity of the two changes governs all future selections.

These tests do not supply autonomous writes. In the ordinary orbit the
first and second pairs are updated physically, and the old contents
return at the next synchronized visit. There is no arbitrary memory
instruction, universal simulation invariant or exact universal halting
test here.

## Verification

[The Lean entry point](../../../Rule30/Quad/AmpMemory.lean) imports the
construction. In `Rule30.Quad.Amp`, the main ordinary results are
`fixed_left`, `fixed_right`, `Machine.run`, `alternate`, `archive`,
`Station.handoff`, `physical`, `sweep`, `recorded` and `chained`.
The intervention results include `Station.receive`, `retained`,
`extended`, `redirect`, `revise_run`, `revise_all` and `single`.
Finite tables are checked by the Lean kernel. The recurrence and
unbounded sequence of stations follow by induction.

[The independent replay](quad_amp.py) uses physical Rule 30 windows.
The program argument is a sequence of `DEZ` triples. The output columns
give the stage and tick, incoming command, first written pair, outgoing
command and second written pair.

```sh
python3 -m research quad_amp 010110001
python3 -m research quad_amp 010110001 --archive
python3 -m research quad_amp 010110001 --archive --change E
python3 -m unittest discover -s tests -p test_quad_amp.py
```

Only the third command applies a diagnostic flip. The archive replays
reach tick 65,546 and cover the first two records. The infinite result
does not extrapolate from these samples.
