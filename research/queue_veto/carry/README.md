# A Penta computation continues after its stationary report

Each [Vane-equipped installation](../rekey/README.md) now supports
the **entire unbounded five-rule computation on the same Rule 30 row**.
The moving reader keeps finding new taps, measuring write masks and
reading newly generated queue symbols. It can do so arbitrarily long
after the stationary latch has stored its bit.

This is still a moving observer with unbounded external work. One chosen
report drives the stationary latch. A later positive report does not
change an earlier stored negative. Rule 30 universality remains open.

## Why the moving clock survives

The old masked clock kept the original tap positions only through
the selected rank. The new reader locates **every** tap using one
rule, allowing higher ones to move when the receiver is installed.

Measure sites in coordinates moving east one cell per tick. Start
at tick 1, with 32 ticks per strobe. For rank `j`, compare the
moving row at strobe zero to the moving row at strobe `2^j`.
The first disagreement when scanning west from the right endpoint
is the tap. The [endpoint](../../../Rule30/QueueVetoCarryPast.lean) of the
initial row is exactly two sites east of the frame's origin.
Neither the private appointment nor the public deadline enters the
search rule.

The right half returns. The whole moving row cannot return because,
starting 1,034,845 ticks after the public deadline, the stationary
register changes phase every 1,048,576 ticks while its entire western
control repeats. This also excludes a shorter moving period, since
a suitable multiple would be a longer period. [Active](../../../Rule30/QueueVetoCarryActive.lean)
and [Find](../../../Rule30/QueueVetoCarryFind.lean) give a finite search bound.
[Panel](../../../Rule30/QueueVetoCarryPanel.lean) proves the original tap
positions and complete histories agree through the selected rank.

## What the reader does

The [walker](../../../Rule30/QueueVetoCarryBoot.lean) starts at zero and reads
the unary length markers. The first marker uses the known fixed
rank-zero tap. All later marker, head and write taps can be found
from snapshots taken strictly before the read. A search can be long
and requires remembering past samples.

[Reader](../../../Rule30/QueueVetoCarryReader.lean) uses the same octal
arithmetic as [Veil](../../penta/veil/README.md). [Run](../../../Rule30/QueueVetoCarryRun.lean)
proves the queue invariant without a maximum command index. The
[chosen physical retry](../../../Rule30/QueueVetoCarryLaunch.lean) still has
the correct phase even if earlier dates change due to the new taps.
Flipping the moving retry alone reverses the stationary detector.
No flip is used during ordinary execution.

For every generated position `n`, the [write history](../../../Rule30/QueueVetoCarryWrites.lean)
identifies its producing command and exact appendant index. The tap
at rank `3n+1` first supplies a mask and later supplies the corresponding
head. [Links](../../../Rule30/QueueVetoCarryLinks.lean) identifies the raw sites
and ticks of both events. New taps strictly farther west in moving
coordinates are used after every finite cutoff. The external walker
selects the appendant, reads the mask and computes the next date.

## Two different halt statements

[Station](../../../Rule30/QueueVetoCarryStation.lean) uses the full source
input. It selects Pulse slot `input length + j`, for any nonnegative
`j`, so that all startup ranks are retained. The following
[results](../../../Rule30/QueueVetoCarryResult.lean) have different quantifiers.

* On **any one installation**, the unbounded moving reader sees a
  positive scheduled command iff the encoded two-counter machine
  terminates. The same verdict survives any finite cutoff.
* The **fixed two-column alarm** on this row reports exactly the value
  of the chosen command. Its stored positive repeats every 2,097,152
  ticks. A nonterminating source gives permanent silence.
* Across a cofinal set of separately prepared installations, at least
  one stationary report occurs iff the two-counter machine terminates.

The remaining problem is to connect arbitrarily late command reports
to a stationary detector on one installation, with no false positives
and no external selection of a contact.

```sh
lake build Rule30.QueueVetoCarryPast
```

## Finite replay of fresh taps

The one-rule example starts with `1` and appends `1` on every high.
It keeps a singleton forever. The chosen retry of its first generated
head reaches the Pin aperture at tick 269,153. The public deadline is
78,781,016. The clock discovers rank seven at offset −33, whereas the
original bare panel placed it at −34. The mask for the seventh generated
symbol is measured on ray −74 at tick 268,435,297, after the first
stationary alarm. The head there reads high at tick 402,653,025.

```sh
make preload_fast
g++ -O3 -std=c++17 native/queue_veto_carry.cpp -o /tmp/queue_veto_carry
python3 -m research queue_veto_carry --native /tmp/queue_veto_carry --last 7
CARRY_NATIVE=/tmp/queue_veto_carry python3 -m unittest discover -s tests -p test_queue_veto_carry.py
```

The replay clips the 128 eastern moving rays of the actual preparation.
It advances every tick through the next mask at 2,147,483,489, checking
the newly discovered taps and every generated head through command seven.
The stationary alarm lies outside this moving clip and follows from Lean.
