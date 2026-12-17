# A physical test of one selected Queue launch

[Focus](../../../Rule30/CompassQueueFlareFocus.lean) tests the head of a real
moving Queue. The entire computation, including every prior command,
uses **one calibrated clock** on an ordinary, unedited Rule 30 row.
The stationary detector watches **0011 at −2 through 1 every tick**.

For every cyclic table and marked phase, choose a count k of initial
symbols to process. The encoder for this choice triggers the detector
exactly when k is at most the input length and the source configuration
after k steps has the marked phase and a one at the head.
[Focus.Any.response](../../../Rule30/CompassQueueFlareFocusAny.lean) formalizes
this statement. Empty tapes and trajectories that never mark are
silent. A mark at a different command can be missed.

The count is a setup parameter and can be a function of the input.
The examples use only the first command, the input length or that
length minus one. For an arbitrary selector its computation would
have to be accounted for separately. **Detecting a mark at an
unselected, unknown command remains open.**

## Time of the test

Write the initial tape as u followed by w, with |u| = k. Let A be the
concatenation of the appendants for ones in u, using the phase at
each input position. Computing A passes once over u without visiting
any generated symbols. After k commands the queue is exactly wA.
The Queue launch address at that point is j = 3k. The elapsed number
of strobes is

    n = 2^j − launch(0,u) + 2^(j+3|w|) body(A).

The first difference is nonnegative. The derivation uses the Queue
digit 4+2b for a symbol b, octal least significant digit first, with
launch(j,v) equal to 2^j times (body(v)+1). Contributions from w
cancel exactly. In particular the number of strobes, selected
location, polarity and finite patch width use **no bits of w**.

`Focus.costed` proves that consecutive prefix times differ by the
actual Queue command cost. `Focus.Any.preceding` gives the moving
reader's parsed tape and unique command duration at **every** such
earlier state. The same clock reaches the selected command with no
reset. The reader uses the initial launch age, the appendant lengths
and an unbounded moving aperture. It reads program bits from the
physical header. This is a passive verification of the source
trajectory. The fixed alarm never uses this reader.

## Placement and intervention

For the canonical raw header, put a one at each end of the
concatenated appendant bits. Advance one tick in the moving frame.
The strobe period P is two raised to the larger of one and the raw
header length. A faster existing dyadic origin can also be used.
Place the [key](../flare_switch/README.md) so that the moving
tap j+1 coincides with the data cell of its opening word after
t = Pn physical ticks. The construction solves for the lower
predecessors. From the selected tap upward it keeps the calibrated
source at **every tick**, including the initial state.

| Quantity | Value |
| --- | --- |
| Key station | 10+8t |
| Data cell at opening | 159+104t |
| First alarm when the sampled head is one | 315+209t |
| Alarm when the sampled head is zero or absent | Never |

The key's polarity is the complement of the origin tap at strobe
2^j. Earlier openings and unrelated earlier alarms are excluded.
Changing just the sampled tap during a separate diagnostic orbit
always reverses the verdict. More strongly, for inputs u0v and u1v
the **entire ordinary rows** differ only at this one physical cell
at the common opening. The suffix upper rays differ initially by
the age shift 2^(j+1). The lower key profiles coincide at opening.

For the canonical encoder a request beyond the first pass or at a
different phase routes to the same fixed silent empty installation.
Its fixed left period is 143 and the right exterior is blank. Timing
and width grow exponentially in the processed input and its writes.
The setup is a timed construction. It does not wait indefinitely
for a future marked command.

## Three examples with one period-two raw program

Use the [NOR program](../flare_nor/README.md), whose four
appendants are empty, empty, `0101` and `1`, marking phase one.

* [Near](../../../Rule30/CompassQueueFlareFocusNear.lean) tests the first
  promoted symbol. After an initial one the opening is at tick 2,
  with a positive alarm at 733. After a zero the opening is at 6,
  with a positive alarm at 1569. This fixes the earlier miss on
  `01` and gives the full halting equivalence on every tape of
  length at most three. Tape `1010` marks at step five and is
  silent on this installation.
* [Full](../../../Rule30/CompassQueueFlareFocusFull.lean) consumes the whole
  original tape `100b(1010)^(m+1)1`, then tests the first **generated**
  symbol. There have been m+1 genuine four-symbol writes. The
  generated queue is an optional `1` according to b followed by
  m+1 copies of `0101`. Timing depends on the full processed input,
  including b. The first source mark on b = 1 is exactly at the test.
  For b = 0 the calibrated Queue continues issuing nonempty writes
  forever and the physical alarm never fires.
* [Last](../../../Rule30/CompassQueueFlareFocusLast.lean) takes the common
  prefix `1001(1010)^(m+1)1` and suffix b. The same m+1 genuine
  writes precede promotion. Both tapes have exactly the same
  schedule. The final initial bit is promoted in front of the
  generated word `1(0101)^(m+1)`. This is the first source mark
  for b = 1. The b = 0 branch also goes on writing forever without
  a mark. At opening one cell exchanges the full physical futures.

## Checks and costs

    python -m research compass_queue_flare_focus --diagnostic
    python -m unittest discover -s tests -p 'test_compass_queue_flare_focus.py'

The executable checks actual Rule 30 rows for short cases, using
`Near` and a canonical raw program with appendants `1`, empty,
empty. The latter writes a one on input `1`, opens on that generated
symbol at tick 98 and first shows `0011` at tick 20,797. For its
inputs `10` and `11` the common opening is 770 and the data cell is
80,239. The positive alarm is at 161,245. Scalar and AVX-512 samples
agree. A finite replay alone cannot establish permanent silence.

For Full and Last, the executable reports **schedules only**.
Even the smallest Last opening takes 58,080,889,611,698 physical
ticks. The tests compare the symbolic costs with actual source
steps and Queue ranks. The ordinary-orbit results for these large
examples are Lean theorems, independent of numerical sampling.
