# Two generated children in the same Rule 30 memory

Two successive [Queue](../../../Rule30/HiddenTileWillowQueue.lean) launches
can each be necessary for a **stationary** clock to break.
The first writes a bit. The second copies it to a different site
and writes its own bit beside it. Both bits can survive arbitrarily
many further positive jobs. A third type of job reads their conjunction
into a final raw Queue move. That move drives the
[Elm oscillator](../elm/README.md) at site zero.

The row has fixed periodic tails and one finite patch. Each ordinary
trajectory uses Rule 30 alone. The comparisons involving a bit flip
are separate diagnostic runs. The jobs have fresh, preinstalled
loaders at a fixed spacing. They share a physical register. They do
not yet consume a single unbounded queue or schedule future jobs
from the register.

Import `Rule30.HiddenTileWillowBoth`. The theorems below are in
`Rule30.HiddenTile.Willow`.

## A direct experiment

```
python3 -m research hidden_tile_willow 11 --wait 1
python3 -m research hidden_tile_willow 11 --wait 1 --veto 0
python3 -m research hidden_tile_willow 11 --wait 1 --veto 1
python3 -m research hidden_tile_willow 11 --wait 1 --veto 2
```

With three jobs the row contains 110,159 patch cells. The two slots
are read in order at ticks 0, 416, 832 and 1248. A veto here means
a single flip on the actual generated child at the indicated tick
and site. The commands after that job are retained.

| Edit | Slot history | First 00100 at sites 0–4 | First break at site 0 |
| --- | --- | ---: | ---: |
| none | 00, 01, 11, 11 | 703122 | 703144 |
| 234 at 110032 | 00, 00, 01, 01 | never | never |
| 650 at 109840 | 00, 01, 10, 10 | never | never |
| 1066 at 109648 | 00, 01, 11, 01 | never | never |

The first break is the first time the bit differs from the bit
101 ticks earlier. The replay checks every tick through 703162 and
verifies each moving aperture, command, input packet and output packet
on the real trajectory. The all-time negative results follow from
[the Lean proofs](../../../Rule30/HiddenTileWillowBoth.lean).

* `waitFor.generated` identifies the two raw positive occupancies
  and proves that a clock break occurs iff both occur.
* `waitFor.retained` reads the two physical slots at every later
  job boundary through the whole waiting list.
* `waitFor.necessary` proves that, in the all-positive example of
  any length, editing **any one** generated child suppresses the
  word detector and maintains the original clock for all time.
* `waitFor.first` and `waitFor.second` also cover the other inputs.
  On a miss, the same edit toggles a control site. Only the
  positive branch has a generated child there.

## What the jobs do

For n jobs let C be `center n`. At job index k let T = 416k and
J = C − 192k. [Place](../../../Rule30/HiddenTileWillowPlace.lean) gives the
unshifted coordinates. Every input uses the same program
`([1], ε)` with marked phase 1. The writer is in phase 0. A one
appends a one, read at the next launch in phase 1. A zero leaves
the queue empty. The apertures include a sample of the table
one tick after launch.

| Tick | Site | Meaning |
| ---: | ---: | --- |
| T | J+4, J+7 | Current pair of bits |
| T+136 | J−212 | Raw writer tap |
| T+142 | J−216 to J−203 | Empty comparison band on a miss |
| T+234 | J−119 | Generated positive head or the idle control bit |
| T+234 | J−108 to J−101 | Retained packet |
| T+416 | J−188, J−185 | Next pair of bits |

[Contact](../../../Rule30/HiddenTileWillowContact.lean) shows that flipping
the positive writer prevents every positive parse on the later
launch. Flipping the generated head prevents its occupied parse.
The latter edit also has a certified downstream effect on the
entire register program. The corresponding claim about downstream
behavior is not needed or made for the writer edit.

Each job has a static input map from four slots to four slots, a
fresh raw datum, and a static output map from five states to four.
A slot number is twice the first bit plus the second. At the child
time the incoming slot has been lifted to the same packet on
either path. The tap is bit eight of the adjacent 19-bit command.
A positive child puts a physical zero there. Changing it swaps
commands 131157 and 131413. Their low boundary histories agree.
The [shield](../../../Rule30/HiddenTileWillowFlip.lean) preserves all
subsequent commands.

| Slot after input map | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Packet state at child time | 3 | 1 | 2 | 4 |
| Released on miss | 2 | 3 | 4 | 1 |
| Released on generated head | 4 | 0 | 2 | 3 |

The output map reads the released state. With input map
`[0,3,0,3]` and output map `[0,2,0,3,1]` this gives the
[push](../../../Rule30/HiddenTileWillowPair.lean) operation. It copies the
second bit to the first and writes the child occupancy to the
second. The retention job uses an identity input map and
`[1,1,2,3,0]`. It retains both bits on a positive child. A miss
instead toggles the first.

## General guarantee

For any list of jobs, initial slot and final Boolean test on
the four slots, [Board](../../../Rule30/HiddenTileWillowBoard.lean) proves
`prepared`, `length_bound` and `measured`. The patch has at most
101239 + 3104n bits. The static maps are compiled independently of
the evolving slot. Loading the commands uses a moving-frame inverse
scan. A change to a job can alter other initial tape cells.
Changing the initial slot alone replaces just the eight packet bits.

[Place](../../../Rule30/HiddenTileWillowPlace.lean) proves `report`,
`contacts`, `stored`, `finalRow` and `resultAt`. The last of these
equates both stationary alarms to occupation of the terminal
generated launch. [Veto](../../../Rule30/HiddenTileWillowVeto.lean) proves
`intervention` at every job. The result agrees with evaluating the
same program with the one selected release reversed. The terminal
test and the stationary observations have the same guarantees
after that physical edit.
