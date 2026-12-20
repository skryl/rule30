# A two-bit register chooses its next population test

Two bits of working memory return to physical sites **4 and 7** after
each instruction. Let s be their value in binary, from 0 to 3, with
the high bit at site 4. Each instruction carries a binary word w, a
nonnegative floor k and a table of five output states. With h ones
in w, the update is

    d = min(4, h + s − k)
    next = table[d]

The floor must be available, meaning k ≤ h+s. The common program
works for **every** initial state if each instruction has k ≤ h.
Each step uses 79,956 + 1,854·length(w) − 153k ticks. The table and
the length and floor are known at installation. No population or
state transition is computed by the installer.

For example take a word with one more one than its floor and use
the table 01230. Then d = s+1 and the table adds one modulo four.
The old low bit controls whether the high bit changes. A run starting
at 10 gives 11, 00, 01. Replacing the first word by a word with
exactly k ones instead preserves 10. The next instruction reads the
actual returned pair.

## Exactly two independent input cells

The [raw pin construction](../../../Rule30/GridRevisitQuartPins.lean)
sets only sites 73 and 78 to the chosen high and low bit. Every
other initial cell on the whole line agrees across the four runs.
After 69,693 ticks the register at 4 and 7 contains these two bits.
All subsequent visits obey the update above. An ultimately periodic
program still has common periodic exteriors. The returned code is
redundant, so this initial two-cell guarantee does not by itself
authorize edits to the two readout sites during a run.

~~~sh
python -m research.general.grid_revisit.grid_revisit_quart 01230/0/1 --initial 3 --pins
lake build Rule30.GridRevisitQuartPins
~~~

Starting with 11, this returns 00 at tick 151,503. Starting with 10,
changing only site 78, returns 11 at that tick. The initial low bit
thus changes the returned high bit through the generated carry.

## Physical construction

1. Encode s as [Holly](../../hidden_tile/holly_home/README.md)
   value 0, 3, 4 or 5 respectively. These are redundant register
   codes with the two stated raw bits. A common launch followed by
   a [241-site strip](../../../Rule30/GridRevisitQuartLaunch.lean)
   puts the pulse at site −844 after 1,152 ticks, with a further
   delay of 17s ticks.
2. At tick 1,152 the word is exposed just to its west as literal
   828-site [packets](../../hidden_tile/balance/README.md). Each
   packet costs 714 ticks plus 17 times its bit. At the common
   cutoff 714·length(w) + 17k ticks later the number of remaining
   17-tick periods is h+s−k. The [delay law](../../../Rule30/GridRevisitThreshold.lean)
   and the [gate](../../../Rule30/GridRevisitQuartGate.lean)
   allow this number to grow without bound.
3. A [278-site receiver](../../../Rule30/GridRevisitQuartFace.lean)
   observes one of five arrival classes. After another 217 ticks
   it has produced Holly values 3, 6, 4, 1 or 0 respectively.
   For class four the proof uses only the first 68 idle pairs.
   Any continuation then works, including an arbitrarily late
   pulse. All five classes provide the same western boundary
   history until the landing. The finite certificate propagates
   five-bit sets of unknown endings along the eastern edge.
4. The [return flight](../../../Rule30/GridRevisitQuartStation.lean)
   uses parameter 6,657 + 114·length(w) − 17k. Its programmable
   output table sets the next two bits and restores the complete
   unused western supply. No intervention is needed.

## What can be observed

* [Unlimited recurrence](../../../Rule30/GridRevisitQuartSupply.lean)
  holds for any supplied safe stream. An ultimately periodic stream
  gives a [finite patch between periodic exteriors](../../../Rule30/GridRevisitQuartPeriod.lean)
  shared by all four starting states. The western period may depend
  on the program.
* [Finite programs](../../../Rule30/GridRevisitQuartAlarm.lean) have a
  separate all-ticks alarm. Shift the register east by a distance
  determined by the total time budget. A final table selects any
  set of accepting states. The fixed 193-cell pattern at sites
  −194 through −2 appears exactly once on acceptance and never
  otherwise. The exteriors have periods 2 and 26 for every such run.
  This result requires a legal trajectory, even for programs using
  a floor partly paid by the preceding state.
* The register alone keeps four states. Each count can be large,
  but only its class survives the receiver. A general machine
  would need to retain and revise more data, generate control from
  it, and detect a halt without a prespecified final instruction.

## Check the ordinary orbit

The [replay](grid_revisit_quart.py) follows one initial row to the
last register visit. It checks the data packets, the launch and
receiver fields, the pulse positions for the first four delays,
each received packet and the two returning bits. The finite alarm
is a separate Lean theorem.

~~~sh
make orbit_fast preload_fast
python -m research.general.grid_revisit.grid_revisit_quart 01230/1/110 01230/0/1 01230/0/1 --initial 2
python -m unittest discover -s tests/python/general -p test_grid_revisit_quart.py -v
lake build Rule30.GridRevisitQuartPeriod Rule30.GridRevisitQuartAlarm
~~~

The example returns 11, 00 and 01 at ticks 85,365, 167,175 and
248,985. The [tests](../../../tests/python/general/test_grid_revisit_quart.py)
cover every register input and all five delay classes.

## Arbitrary four-state branches

A [branching program](../../../Rule30/GridRevisitQuartSwitch.lean)
is a finite list. Each step names an input bit and provides two
arbitrary functions from the four states to themselves. The bit
selects which function to apply to the current state. A missing
input bit is zero. The same index may be used repeatedly in the list.

The [compiler](grid_revisit_switch.py) implements **all 65,536 pairs**
of functions. Each test uses eight jobs of 81,810 ticks with one
literal packet each, up to three copies of each polarity of the
selected input bit. The tables, floors, timings and addresses are
independent of the input. Their jobs read a fresh supply of packets.
This gives serial computation on a finite encoded input. It does
not turn a single data packet into a persistent random-access cell.

To see how one conditional function works, pick an ordering a,b,c,d
of the states and any target e. First relabel a,b,c,d as 0,1,2,3.
Then send one bit with table a,b,c,d,e. Zero restores the old state.
One follows the path a→b→c→d→e. A breadth first search finds all
256 functions by composing at most three such paths. The next
relabeling can always be folded into the preceding output table,
so four jobs suffice after padding. Apply a conditional function
with the complemented input and a second one with the input itself.
One applies the selected function while the other is the identity.

Lean checks the full four-job catalog for both bit values and every
starting state by kernel reduction. The theorem `Switch.detected`
covers any list of these tests and any accepting set. The alarm uses
the same detector and exteriors as above. Its prearranged time depends
only on the number of tests, with 654,480 ticks per test and 69,537
ticks for the final table before transport to the detector.

For example, choose between flipping the high bit and flipping the
low bit only if the high bit is set. With input one and register
10, the [ordinary replay](grid_revisit_quart.py) returns 11 at
tick 654,480.

~~~sh
python - <<'PY'
from research.general.grid_revisit.grid_revisit_switch import switch
from research.general.grid_revisit.grid_revisit_quart import replay
print(replay(switch(True, (2,3,0,1), (0,1,3,2)), initial=2))
PY
python -m unittest discover -s tests/python/general -p test_grid_revisit_switch.py -v
lake build Rule30.GridRevisitQuartSwitch
~~~
