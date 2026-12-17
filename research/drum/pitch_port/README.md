# Two live cells can load or mask a Pitch bit

[Drum Pitch](../pitch/README.md) recirculates a single bit indefinitely.
Here the same orbit gains a physical write port with separate **data**
and **mask** cells. Each slot can take a fresh value from the western
program, keep or clear its stored bit, and optionally complement the
result. A fixed program handles either initial bit. Only the site −1
changes between the two initial rows.

## The rule at the port

Let b be the current input. In a slot of D = 20R blocks, every eligible
low-register lamp in the first 15R blocks equals b. Let h be the
absolute block number of the slot's local block D−5. Read two cells
at tick 39h. Data u occupies −8−18h and mask v occupies −5−18h.
A closing instruction selects an optional inversion w.

    next pin = (u AND (b OR NOT v)) XOR w

| Mask v | Data u | With w = 0 | With w = 1 |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 1 |
| 0 | 1 | 1 | 0 |
| 1 | 0 | 0 | 1 |
| 1 | 1 | b | NOT b |

Mask zero loads the data cell. Mask one computes AND, or NAND when
the closing instruction inverts. The next pin lies five blocks later,
at tick 39(h+5) on site −1−18(h+5). The full phase-zero packet and
the three auxiliary cells are restored there.

For R = 6 the first two controls are at tick 4485, sites −2078 and
−2075. The resulting pin appears at tick 4680, site −2161.

## Autonomous programs and independent tests

The [orbit theorem](../../../Rule30/DrumPitchPort.lean) repeats any nonempty
finite program forever, with an ultimately periodic western tail and
arbitrary eastern continuation. The encoder reads only the instructions
when preparing the west. It never evaluates the running bit. Each
three-bit instruction gives u, v and w in that order. The first two
appear as ordinary cells during execution.

The following are separate intervention experiments.

* Invert an eligible lamp in any slot. The very next pin changes **if
  and only if both controls are high**. Thus the same physical path
  either propagates or suppresses the change. A later load can erase it.
* Replace one or both control cells at their actual tick. The next pin
  obeys the new setting, including when the old instruction specified
  a different setting. After 13 ticks the whole unread western half-line
  agrees with the unedited run. [The shield proof](../../../Rule30/DrumPitchPortShield.lean)
  works for every eastern continuation.
* With the default high controls programmed, an external source may
  instead set those two sites in successive slots. Lean verifies any
  finite sequence of these writes, restoring readiness at every step.

The four western command words differ at just two cells **at the time
of the port**. Changing the compiled program can change a larger
region of the initial western tape.

## Scope

The automatic fresh inputs are programmed in advance. Supplying
unpredicted new values via the intervention interface still requires an
external writer. The controls have no proven route from distant earlier
lamps on the same orbit. This is a one-bit register with a periodic
program. It leaves [Pitch's full delay](../../penta/pitch/README.md), register
toggle and stationary alarm open.

## Replay

```sh
make orbit_fast
python -m research drum_pitch_port
python -m research drum_pitch_port --start 1
python -m research drum_pitch_port 100 111 110 000
python -m unittest discover -s tests -p test_drum_pitch_port.py -v
```

The default program uses all eight instructions. Each replay checks
320 blocks and 40 interventions. In each slot it tries all three
alternative control pairs and two separate lamp inversions. Every
diagnostic run checks every remaining 12-cell slot boundary.
