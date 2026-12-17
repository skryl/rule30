# Read, rewrite and reread a hidden bit

A Rule 30 program repeatedly finds a bit beyond the visible registers,
loads it, changes it, and puts it back. At the next visit both registers
and an earlier side bit are exactly as before. The value that distinguishes
the two cases is now at offset 51.

A second family sends a pulse through a blank interval of any specified
length, computes NOR with the stored answer, and brings the result back
as the next input. Each program runs on one uninterrupted orbit.

## The hidden read

Offsets are measured from the controller end. The right word starts
at offset 1, low bit first. The initial word is

```python
0xB4890FC80073757 | bit << 50 | extra << 60
```

Here `extra` is any nonnegative integer. The two settings of `bit`
differ only at site 51. Sites 1 through 50 are identical at every
visit, including both [Duet](../../watch/duet/README.md) registers at offsets 4
and 36 and the [Vault](../../watch/vault/README.md) side bit at offset 47.

```sh
python3 -m research watch_head '~' --rounds 4 --check
python3 -m research watch_head '~' --rounds 4 --change 2
python3 -m research watch_head '10=~' --initial 1 --extra 0xbad --check
```

The first example begins at site 0 with a stored zero.

| Operation | Tick | Site | Value |
|---|---:|---:|---:|
| Stored bit | 0 | 51 | 0 |
| First effective read | 34 | 35 | 0 |
| Loaded high register | 214 | −27 | 1 |
| High register after the operation | 274 | −51 | 0 |
| New stored bit | 920 | −277 | 1 |
| Next effective read | 954 | −293 | 1 |
| Next stored bit | 1,840 | −605 | 0 |

The [moving reader](../../watch/ray/README.md) sees the same effective symbols for
the first 34 ticks. One controller therefore works for both values and
every valid high suffix. After 180 more ticks the low register is one
and the high register is the complement of the read value. The unary
operation runs on these registers. A 646-tick return restores the
visible word and installs the new hidden bit.

The inverter takes 920 ticks and moves 328 sites left on every visit.
`=` preserves the bit, `~` complements it and `0` or `1` sets the
corresponding constant. Any nonempty list can repeat forever. The
second replay is a diagnostic. It flips only the stored zero at visit
2. The Lean theorem covers any even visit of the inverter starting at
zero, and proves opposite readouts at every subsequent visit.

## A blank interval of arbitrary length

```sh
python3 -m research watch_head 0,0 7,0 --rounds 2 --check
python3 -m research watch_head 151,1 --initial 1 --extra 0xa3f --check
```

A command `d,a` places argument a at offset 0 and uses the previous
answer b at offset 1. With n = 2d + 1 the pulse begins at −2n−1.
Every cell from −2n through −1 is zero. In the frame moving one site
left per tick the blank interval shortens by two each tick. The OR
of the two inputs survives until the pulse arrives. Tick n+1 gives
NOR(a,b) at physical site −n relative to the starting controller.

The program then loads the registers, exposes that answer and returns
it to offset 1. This takes 566 additional ticks. The whole command
lasts 2d + 568 ticks and moves 2d + 231 sites left. Both the argument
and the delay can vary freely from command to command. For a repeated
list the next visit consumes the previous visit's actual result.

## Stationary exit

```sh
python3 -m research watch_head '~' --ops '' --check
python3 -m research watch_head '~' --initial 1 --ops '' --check
python3 -m research watch_head 1,1 --ops '1?' --check
```

The finite version passes the final read to the stationary accumulator.
The same period-155 left background and blank right background work
for every list, input and accumulator program. The first two examples
place the final bit at site 2 at tick 31,904. The first run produces its
first `01` at sites 0 and 1 at tick 31,905. The second reaches the
permanent silence certificate at tick 31,964. In the third run the
accumulator changes the zero supplied by the NOR gate to a one, then
reports at tick 23,941.

For an unedited orbit `--check` compares the Python reconstruction with
the separate light-cone runner. In finite mode it checks every detector
observation through the first report or the silence certificate. Infinite
silence follows from the proved invariant of the final accumulator.

## Proofs and limits

Import [`Rule30.WatchHeadWall`](../../../Rule30/WatchHeadWall.lean). The main
results are under `Rule30.Watched.Control.Motion.Head`.

| Module | Guarantees |
|---|---|
| [WatchHeadLoop](../../../Rule30/WatchHeadLoop.lean) and [WatchHeadDrive](../../../Rule30/WatchHeadDrive.lean) | The controller restores its entire left rail, has an ultimately periodic background, and executes every visit in an unbounded repetition. |
| [WatchHeadSensor](../../../Rule30/WatchHeadSensor.lean) and [WatchHeadRead](../../../Rule30/WatchHeadRead.lean) | One input cell varies, the first 34 symbols agree, and the read, load, operation and rewrite occur at explicit sites. |
| [WatchHeadPersistent](../../../Rule30/WatchHeadPersistent.lean) | `Hidden.every`, `Hidden.recurrent` and `Hidden.lasting` cover ordinary repetition and the separate intervention. |
| [WatchHeadDirect](../../../Rule30/WatchHeadDirect.lean) and [WatchHeadRun](../../../Rule30/WatchHeadRun.lean) | `Gap.formula` and `Gap.every` verify the pulse path, input OR and physical reloading on each visit. |
| [WatchHeadTerminal](../../../Rule30/WatchHeadTerminal.lean) and [WatchHeadWall](../../../Rule30/WatchHeadWall.lean) | `Terminal.encoded`, `Hidden.schedule` and `Gap.schedule` give fixed backgrounds and the exact stationary outcome. |

The repeating controller can have a program-dependent left period.
The arbitrary delay in the NOR program is supplied with the command.
Both families preserve one logical bit through every read and rewrite.
They do not yet give a controller that chooses arbitrary stored records
at unbounded depths while preserving all remaining records.
