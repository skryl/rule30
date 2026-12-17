# A stationary packet synchronized with an interpreter write

[Piano.universal](../../../Rule30/CopperPianoResult.lean) applies directly to the
[fixed eight-phase interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchFixed.lean),
for every finite two-counter program, label and input. An installation
chooses a phase-zero command rank `K` from the input width and a natural
index. It requires no target execution, outcome or halting-time estimate.

**The stationary packet alone always arrives.** The exact criterion asks
whether **any authentic command launches within 128 ticks starting at the
first stationary 01**. A positive answer forces a terminal cycle. If the
program halts, arbitrarily late requested ranks give positive answers.
This uses a family of boards. Each rank gets a new finite patch between
the same periodic tails. The authentic launch clock is still external.

## How it works

Let `u` be the true initial tag tape, `E` its binary Queue age, and `P`
the period of the moving Rule 30 clock. A terminal cycle starts with the
phase-zero tape `10000000`. On consuming the leading one the machine
writes a 12-bit appendant, giving `0000000001000000000`. The two ages
are exactly `517·2^K` and `2099206·2^K`.

| Quantity | Value |
|---|---|
| Requested command | `K = 8·(length(u)+3+index)` |
| Sender tick | `T = P·(517·2^K − E)` |
| Expected write duration | `G = P·2098689·2^K` |
| Cable length | `L = floor((G−73)/129)` |
| First 01 at sites 0, 1 | `T+73+129·L` |

The command interval `[T+G−128,T+G+128]` contains only one multiple
of `P` because `P>128`. A launch in the 129-tick observation window
must be exactly at `T+G`. The power of two in the age fixes its command
number. The odd part fixes the entire tape. Thus the matched command is
precisely `K+1`, with the exact configuration immediately following the
terminal write. In particular the true singleton is present at `K+40`.
The test never compares tape contents.

## What is physically coupled

* [Piano.actual](../../../Rule30/CopperPianoRank.lean) gives the unique moving
  parse and step duration at every command. [Piano.bit](../../../Rule30/CopperPianoMotion.lean)
  proves that the heads through rank `K` are literal Rule 30 bits.
* [Piano.deliver](../../../Rule30/CopperPianoResult.lean) applies when command
  `K` is a true singleton. The actual raw launch head **is the sender pin**
  at tick `T`. Its signal reaches the fixed station before or at the next
  launch, with at most 128 ticks to spare. A separate diagnostic flip of
  just that head suppresses the station forever. The edited row agrees
  everywhere with an ordinary comparison orbit at that tick.
* [Piano.exactAfter](../../../Rule30/CopperPianoContact.lean) and
  [Piano.sound](../../../Rule30/CopperPianoContact.lean) prove that any synchronized
  arrival implies a halt. They use the configuration after the write and
  do not assume the observer already knows the rank.
* [Piano.universalCycle](../../../Rule30/CopperPianoResult.lean) proves that the
  halt case has direct physical sends every 40 commands from some point,
  one installation per requested rank. A single ordinary orbit on each
  board suffices for both the interpreter and the packet.

The receiver has fixed size. Its first occurrence can be recorded with
finite state. The unresolved tasks are to supply the authentic launch
strobe locally and make the repeated attempts on a common board. Without
these, asynchronous packets on nonhalting inputs prevent this from giving
a local universality theorem.

## Checks

```sh
lake build Rule30.CopperPianoResult
python3 -m unittest discover -s tests -p 'test_copper_piano.py'
```

[copper_piano.py](copper_piano.py) checks small raw tag executions and exact
age arithmetic. The tests separately replay short Rule 30 cables from
ordinary and edited contact rows. The complete astronomical interpreter
runs are verified by Lean.
