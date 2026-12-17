# A moving register can silence or break a stationary clock

[Switch](../steer_switch/README.md) executes any finite sequence
of commands on a bit moving west. Here the last two ticks deliver the
complement of that bit to [Flare Pin](../../flare/pin/README.md). Read **site 2**
on every tick, starting at zero.

* Final register one keeps the period-11 heartbeat intact forever.
* Final register zero gives the first consecutive lows, ending on the
  first missing high.

The station needs no program length, data, timing or background copy.
The encoder knows the number of instructions and prepares one terminal
contact. A receiver triggered by the unknown halt time of a general
cyclic tag computation remains open.

## Several attempts in one flight

Start the register high. Use one KEEP for each zero in a binary word
and one CLEAR for each one. A high request brings the register low
and later attempts cannot undo it. The clock breaks exactly when the
word contains at least one high. The installed region for these commands
can depend on the whole word. Its construction is independent of the
register bit and never uses the outcome.

There is a separate **diagnostic** with the same initial row for every
word of length n. Install n KEEP commands. At frame i starting from
zero, a high request lowers one physical cell, six sites west of the
current head. Every other cell and every other Rule 30 update remains
untouched. The command at that frame becomes CLEAR. The ordinary and
diagnostic experiments give the same clock verdict for every subset of
successful attempts. Supplying these late requests from an autonomous
sender is still open.

The more general [movie theorem](../../../Rule30/QuickLibrarySteerSwitchBellMovie.lean)
allows one pin intervention at each frame of an arbitrary program,
including AND, OR and LOAD. The output is the complement of the
register computed using exactly the effective instructions.
The proof compares the complete site-2 history, including every tick
before the first intervention and every interval between interventions.
The auxiliary preimage in the proof is never needed by the replay.

## Layout

For n instructions put T = 81n + 2 and
A = 32T + 180 + ((54 − 71T − 180) mod 143).
The initial head is J = A + 1 + 30n. Use the common period-143
Flare background at every site i ≤ 0 with phase 38 + i. Start the
register at J. Any continuation beyond its code is allowed. The
canonical one is blank. Install the western commands by solving the
Rule 30 update backwards as described in
[Board](../../../Rule30/QuickLibrarySteerSwitchBellBoard.lean). The two
shared seam rays and all command words are unchanged from Switch.
The new final edge is prepared with no knowledge of the data.

At frame i, tick 81i, the physical head is at j = J − 30i.
Read the current register at j+1. The command occupies j−9 through
j−3, low bit first. Each generated bit becomes the next instruction's
operand. At frame n sites
j−3 through j+1 read **1000s**. The data cell propagates to j on
the next tick and to j−1 with reversed polarity one tick later.
At that instant the nine cells immediately west of A = j−1 hold
`011011110`. [Port](../../../Rule30/QuickLibrarySteerSwitchBellPort.lean)
proves this independently of every unknown eastern cell.

The positive case has its first double low ending at T + 2A − 3.
[Clock](../../../Rule30/QuickLibrarySteerSwitchBellClock.lean) proves the
exact timing, permanent quiet alternative, fixed exteriors and
parity example. [Action](../../../Rule30/QuickLibrarySteerSwitchBellAction.lean)
and [Latch](../../../Rule30/QuickLibrarySteerSwitchBellLatch.lean) give the
pin semantics, ordinary and diagnostic repeated attempts, and the
single initial cell distinguishing two choices of the first pin.

## Replay

```sh
lake build Rule30.QuickLibrarySteerSwitchBellLatch
make orbit_fast
python -m research quick_library_steer_switch_bell 00100
python -m research quick_library_steer_switch_bell 00100 --diagnostic
python -m research quick_library_steer_switch_bell 00000
python -m unittest discover -s tests -p test_quick_library_steer_switch_bell.py
```

For five attempts the first head is at 13,361. The diagnostic
request in `00100` flips site 13,295 at tick 162. The generated
register enters the Pin at site 13,210 on tick 407. Both experiments
see the first double low ending at 26,824. With `00000` the
oscillator stays intact throughout the replay. Lean covers all future
ticks.
