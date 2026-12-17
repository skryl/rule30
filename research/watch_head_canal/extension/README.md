# Can the queue lay down return stations as it moves?

[Start in blank space](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=BUILD&t=0) ·
[Watch the return](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=BUILD&t=1296) ·
[See the clock break](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=BUILD&t=19486)

**New stations can form in blank space.** A prepared Rule 30 run
builds any chosen number of them and then sends a real packet
back over them. The date is known at installation.

**A strip that stays close throughout every long write cannot
work in the current Binary encoding.** This includes the weaker
requirement that the strip catch up once per heartbeat. It leaves
open a strip available only at particular events, a different
background, and a signal that crosses the gap to a fixed station.

## Two stations built from blank cells

Choose the preparation time T = 128. The row contains a periodic
clock through site 0, a finite 5,694-cell patch and a blank
right tail. The intended packet launch is at 5,781. Even the two
whole 41-cell station blocks ending at 5,740 and 5,781 start
blank. The ordinary orbit reconstructs both.

| Tick | Last site of continuous matching medium | Complete 41-site intervals |
| ---: | ---: | ---: |
| 0 | 4810 | 117 |
| 32 | 5056 | 123 |
| 64 | 5302 | 129 |
| 96 | 5548 | 135 |
| 128 | 5797 | 141 |

These are replay measurements on the positive row. Prepared
cells join a common pattern at different times. No information
travels faster than one site per tick.

At tick 128 the field at the last station is exactly the
[Chime sender](../chime/README.md). Its real output at
tick 298 is 0110. At tick 1296 it produces the 16-bit return
packet. It reappears at 5,740 at tick 1425, reaches site 0 at
19485 and makes the next high disappear at **19486**. The same
procedure with the negative singleton keeps the clock in phase
forever. The two initial patches can differ at many sites.

### General construction

For T > 41 choose station number N = T + 13 and endpoint 41N.
The patch is 40T + 574 cells long. The installer works backwards
from the required Chime row for T ticks. Whenever 41m + 41 < T,
the last m entire station blocks are initially blank. At tick T
each has the correct medium including at least one high. The
packet then passes **every** one of them. The first break is
at T + 1169 + 129N. These results apply also to the much larger
preparation times used by [Lead](../chime_lead/README.md).

The [station proof](../../../Rule30/WatchHeadCanalChimeExtension.lean)
also gives a conservative lower bound through station u+5 at
each tick u through T. The [return proof](../../../Rule30/WatchHeadCanalChimeExtensionReturn.lean)
covers the first positive break and infinite negative trace.

## Why a fixed gap fails on long writes

Follow the active head ray, at tap k+1 during Binary command k.
Let g be the largest permitted distance from the head to the
last intact Canal station. The station may change at every tick.
It can even be ahead of the head. Consider an actual command
that reads a one and appends a nonempty word. Assume the receiver
stays quiet through the command.

* With at least g+4 symbols behind the head there must be a tick
  before the next command at which **no** station that close has
  an intact strip back to the receiver.
* With at least g+2d+5 symbols behind the head there are **d+1
  consecutive ticks** without such a station. For instance, at
  g = 41 and d = 12, a suffix of 70 suffices for a full 13-tick
  interval. Every choice of heartbeat phase misses at least once.

The strip here means the exact periodic medium. The theorem
does not exclude other backgrounds, incomplete strips that
still transmit, or a packet that forms only after the write.

### Proof idea

Each successive tap is at least one site farther west in the
moving frame. The two rays just west of tap j = k+1+g would
therefore have to follow the wall throughout the command.
[Diagonal](../diagonal/README.md) limits the length of
such an interval to P · 2^j + 22 samples for Queue period P.
The actual append duration exceeds that limit. A match can
retreat by at most two sites per tick relative to the moving
head. Applying the same bound to a deeper tap gives a whole
interval of failure for the original gap.

[Escort](../../../Rule30/WatchHeadCanalEscort.lean) proves the bound for
a genuine productive command. [Road](../../../Rule30/WatchHeadCanalEscortRoad.lean)
allows any station at each tick and proves the consecutive gap.
The proof uses the adjacent-tap theorem in Lean. It does not rely
on the separate large experimental rigidity certificate.

```sh
lake build Rule30.WatchHeadCanalChimeExtensionReturn Rule30.WatchHeadCanalEscortRoad
make orbit_fast
python -m research watch_head_canal_extension 128 --front
python -m unittest discover -s tests -p test_watch_head_canal_extension.py -v
```
