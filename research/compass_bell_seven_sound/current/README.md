# Current on the Sound oscillator

The [Tide](../../watch_head_canal/tide/README.md) tag computation can break the
four-cell [Sound](../overview/README.md) oscillator. The first
marked command reads a generated symbol. Flipping its one moving tap
at contact removes the marked parse and preserves the oscillator's
phase forever. On every negative input the tag program continues to
write indefinitely.

Watch absolute sites −3 through 0 every tick. Their ordinary sequence
is

```text
1110 0001 1011 1010 0011 0110 0101 1101 1001 0111 1100 1010 0011
```

A literal `0010` is the alarm. Its first occurrence replaces the last
`0011` of a cycle, at the very first discrepancy between site 0 and
its value thirteen ticks earlier. A stationary pattern test suffices.
No external phase counter, schedule or comparison to earlier rows
is needed.

## The computation

Use the 14-command SparseTag table and raw frames from Tide. Any
neutral prefix is allowed. For any positive `s`, the active bodies
have the same length and multiset of letters.

| Body | Generated behavior | Four sites |
|---|---|---|
| `U^(3s) D U^s E` | First mark at phase 3 on a generated 1 | Break |
| `U^(2s) D U^(2s) E` | Writes continue forever and no mark occurs | Repeat forever |

No regular language separates the two cases at a fixed prefix, even
with `s` restricted to multiples of a given positive integer. There is
no bound on the number of full generated passes before the mark. With
`s = 2^d`, each complete active pass halves both arms. At fixed prefix
length `r` and for each `d ≤ D`, add `4(2^D−2^d)` neutral zero frames
to the prefix. This gives one raw length `N = 14(r+4·2^D+2)`. Every
positive reaches the same generated tape `10000100000` after exactly
`N + 56·2^d + 14d + 3` commands. All `(D+1)2^r` combinations of
prefix and pass count have different physical break times.

## Preparing the receiver

The installer uses one candidate time `T` from Tide, common to the two
bodies with the same prefix and size. The ordinary tag commands run on
the new Rule 30 row. Positive-duration transitions, the live period
`2^28` table, tape parses and raw reports are proved there. On the
positive, `T` is the start of the first marked command. The negative
has no nonempty parse at any address at that instant and continues
through its own later launches.

Set `B = 41(T+7)`. At tick `T` both histories agree everywhere west
of the selected tap at `B+33`. They present the Canal medium in phase
6 through `B` and a common 32-bit preparation `0x006663bc` beginning
at `B+1`, low bit first. The fitting target ends at `B+32`. The tap
and every higher ray come from the actual loaded clock. The choice,
placement and width are shared by the two bodies. The actual raw
word enters through its own launch rank.

Only the selected tap matters. The **entire half-line strictly east
of it is free** on both branches. A 0 enters an invariant lock after
46 ticks. A 1 starts a packet after 57 ticks that travels 41 cells
west per 129 ticks. The first oscillator break occurs at

```text
130 T + 961 + 1677 j
```

on the four sites ending at `−533j`, for every natural `j` on the same
row. On the positive, changing just the selected tap at `T` suppresses
the whole wave and eliminates all simultaneous moving marked parses.
On the negative, toggling the same tap produces the same precisely timed
wave. These are separate causal tests. The ordinary row evolves
autonomously.

There is a second, local intervention at the receiver. On every
earlier `1110` pulse site 4 is high. The arriving packet pulls it
low on the pulse twelve ticks before the break. Restoring this one
cell to 1 at that pulse protects the station and all the oscillators
farther west forever. On the negative input the pin stays high on
every pulse.

The encoding uses a fixed periodic western background, a finite
data interval and a blank eastern tail. The construction has enormous
space and time costs. It requires a prepared appointment computed
from the prefix and remaining length, and covers the indicated promise.
It leaves open a receiver for an unknown first mark of a general tag
computation.

## Checking

Import `Rule30.CompassBellApertureSevenSoundBatch` and open
`Rule30.Watched.Control.Seven.Edge.Sound.Current`.
The main theorems are `works`, `advancing`, `veto`, `continuing`,
`batch`, `distinct`, `free`, `reversal`, `pulses`, `downstream` and
`inseparable`. See `Shell.Choice.aim` in
the parent namespace for the receiver on an arbitrary power-of-two
clock. The three finite checks in `SoundDark` and `SoundLight` cover
the locks and packets under arbitrary allowed continuations.

The executable checks the source through each candidate mark, all
three receiver cases, and every tick of small synthetic contact rows.
Lean proves the full trajectories from the original preparations.

```sh
python -m research compass_bell_aperture_seven_sound_current 010 3
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_current.py'
```
