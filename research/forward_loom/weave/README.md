# Counting matches against a changing Rule 30 bit

A single site supplies the starting bit. Each 0 or 1 in the
program tests whether the bit equals that letter. A dash flips
the bit. Rule 30 accumulates the number of matches in the
arrival time of a traveling pulse. The installer does no
counting or simulation of the changing bit.

On input `1-00`, changing just the initial cell at site 15147
reverses every test.

| Initial bit | State at the three tests | Score | First deviation on ray 0 |
| --- | --- | --- | --- |
| 0 | 011 | 0 | 11558 |
| 1 | 100 | 3 | 11660 |

Ray r at tick t is ordinary site r+t. At the listed tick this
ray falls to zero while the idle clock is high. Both bits of
the idle pair agree with the physical row at every earlier tick.
The higher continuation is completely unrestricted.

## The three carrier blocks

Import `Rule30.ForwardLoomWeaveResult` and open
`Rule30.ForwardLoom.Weave`. The input pin is j+957. The same 957
lower cells start at j for either value. The lower pair follows a
period-34 clock, initially at phase 17. When the pin is zero the
first signal appears at j after 699 ticks. For one it takes 725.
The two signals have 34-bit prefixes 0x722eabc6 and 0x18f15fd58,
lowest site first. The second site is the complement of the
stored bit.

| Block | Width | Idle offset | Incoming 0 | Incoming 1 |
| --- | --- | --- | --- | --- |
| Weigh M | 1401 | 27 | 1095 ticks to 0 | 1061 ticks to 1 |
| Turn N | 1242 | 32 | 980 ticks to 1 | 928 ticks to 0 |
| Erase E | 1293 | 22 | 998 ticks to 0 | 972 ticks to 0 |

Every block passes the idle pair with its stated phase offset up
to the next leading edge. The proof uses the period-34 temporal
component reached by extending the hidden period-17 clock.
`period` checks the fields. `transit` and `run_port` combine eight
finite prefix certificates. Each step splits on as many unknown
upper bits as required. The longest branch takes seven splits.
All transitions are checked by the Lean kernel. `Hot.cross` and
`Loaded.cross` handle arbitrary lengths.

## Program and geometry

Place MNN for 0, NMN for 1, and N for a dash, in traversal order
from east to west. Finish with E. Both test packets span 3885 cells
and have offset 91. Each takes 3003 ticks on a match and 2969 on
a miss. Neither test changes the stored bit. With r tests, g dashes
and h matches, the width W and the arrival tick D are

~~~text
W = 1293 + 3885r + 1242g
D = 1697 + 2969r + 954g + 34h
~~~

The pin delay and final erase exactly compensate for the opposite
turn delays. `normalized` proves this identity. `history` locates
the current bit during the run after every program prefix.
`effect` gives both exact outcomes of changing the pin. A pin flip
complements all matches, so the dates agree exactly when 2h = r.

The constructor `place x j (closed w)` installs the lower row on
[j−W,j+957), uses zeros farther west and keeps x from the pin
onward. The replay sets j = W. With an eastern zero tail this is a
finite patch. The same law applies inside any larger row whose
contact cells satisfy `Loaded`.

The leading edge is a physical signal. Its timing is read on a
moving ray against a reference pair. This result by itself gives
neither a stationary alarm nor a cyclic tag appender.

~~~sh
python -m research forward_loom_weave 1-00 1
python -m unittest discover -s tests -p test_forward_loom_weave.py
~~~
