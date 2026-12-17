# Drum Mirror with automatic reset

The [variable delay wire](../mirror_pump/README.md) now has an automatic
reset. Any finite sequence of three-bit groups and nonnegative waits
can run on one row. The wire handles one group at a time. The next
group starts after the preceding group has been read and cleared.

## Two ways to supply data

| Mode | Prepared at the beginning | During the run |
| --- | --- | --- |
| Controlled | The list of waits alone determines the finite strip. | Three one-cell assignments per group supply any bits. |
| Autonomous | The list of waits and three-bit inputs determine the strip. | Pure Rule 30. Both the launch bits and the arrival bits occur as literal cells. |

The autonomous encoder changes up to three commands per group. One
lookup uses the first input bit, one the first two, and one the full
triple. The western inverse then packs these commands into initial
cells. Changing one command can change many initial cells. The encoder
uses no observed history or predicted halt status.

## Timing

Let A be the number of completed blocks and let n be the current wait.
The block at index j starts at tick 39j, at site −1−18j.

* Bit i, with i from 0 through 2, launches eight ticks into block A+i.
* It arrives at the start of block A+10+8n+3i.
* The original 26-cell register returns at block A+21+8n. The next
  group can start immediately.

For example, the first two triples with zero waits launch at ticks
8, 47, 86 and 827, 866, 905. Their bits arrive at ticks
390, 507, 624 and 1209, 1326, 1443. Each arrival is read directly
at the designated cell. No decoder or accumulated observation is used.

## Why later groups still work

After the third read, 15 extra turns erase the effect of the old
triple on the 26-cell register. This is a local reset. Outside this
region the histories can still differ. The next group requires only
the restored register and its own finite western commands.

The first autonomous command sometimes needs the known seven cells
immediately east of its 19-bit command window when solving the western
inverse. In the integer 15207025 the low 19 bits are the actual command,
2673. The other seven bits specify the known register prefix, 29.
The proof checks that these seven bits are present before using that
inverse. The remaining commands have the ordinary shielding guarantee.

[DrumMirrorSeal](../../../Rule30/DrumMirrorSeal.lean) and
[DrumMirrorCut](../../../Rule30/DrumMirrorCut.lean) prove the local steps,
including the condition that makes an assignment redundant on the
autonomous orbit. [DrumMirrorEntry](../../../Rule30/DrumMirrorEntry.lean) and
[DrumMirrorReset](../../../Rule30/DrumMirrorReset.lean) certify all eight
inputs. [DrumMirrorEpisode](../../../Rule30/DrumMirrorEpisode.lean) verifies one
complete group and [DrumMirrorStream](../../../Rule30/DrumMirrorStream.lean)
proves the list theorem. In the latter, `autonomous` uses ordinary
Rule 30 at both endpoints. The controlled theorems `common`,
`controls`, `relativeRead` and `relativeNext` give a data-independent
setup and its three actual input ports. For a total of B blocks the
initial strip occupies sites −7−57B through 18 with arbitrary exterior.

## Replay

```sh
python -m research drum_mirror_stream 011 101
python -m research drum_mirror_stream 011 101 --controlled
python -m unittest discover -s tests -p test_drum_mirror_stream.py
```

The tests include a single 8736-tick trajectory carrying all eight
triples with unequal waits. They check every instruction, each launch
and arrival, all storage checkpoints and each return of the register.

This is a reusable burst protocol. It leaves five blocks between the
last arrival and the next launch block. It does not yet accept fresh
inputs every block throughout the run. An autonomous computational
source of previously unknown bits remains a separate requirement.
