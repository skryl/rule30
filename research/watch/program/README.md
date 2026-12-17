# Programmable exits from a suspended loop

The stationary detector watches **01 at sites 0 and 1 on every tick**.
One finite patch on the left supplies instructions. The rest of the
left side has a fixed period of 155 cells. Site 1 starts blank. Sites
2 onward hold the word, low bit first, with a blank right background.
The run has no external inputs after initialization.

Two results use this same arrangement.

* **Pass count selects the gate.** The ordinary four-tick update runs
  a finite number of times. The machine then runs a six-tick update
  and a four-tick update alternately forever, unless the alarm fires.
  Changing only the initial number of passes gives all 16 Boolean
  functions of two raw cells. The two operands and all other sites
  to the right are independent of the opcode.
* **Arbitrarily delayed decisions.** A different continuation tests the
  freshly rewritten bit at site 2 after any chosen number of silent
  passes. An alarm follows one tick later if the bit is set. Otherwise
  the whole future is silent. The program can delay the decision of
  each of 16 gates by any multiple of eight ticks. It can also invert
  the decision by running one further four-tick pass.

The pass count is finite and supplied in the initial patch. These
results do not show how to choose an unbounded sequence of new
instructions from growing data, or prove Turing universality.

## Replays

    python3 -m research watch_program --select 5 0 0
    python3 -m research watch_program --select 5 1 0
    python3 -m research watch_program --select 5 0 1
    python3 -m research watch_program --gate 8 1 1 --passes 77

The first three runs use the same 25 four-tick passes. They give an
alarm at tick 350, permanent silence, and an alarm at tick 406.
The fourth run tests AND after 77 passes and reports at tick 309.
The Python replay evaluates a full physical cone tick by tick and
checks it against an independent execution of the commands. Its
simulation limit affects only how much of the orbit is displayed.

## One word layout for every operation

Let the opcode be g, with bits indexed from zero. The desired truth
value is bit a + 2b of g. Set the initial word to 0x220ab6 with a
in bit 13 and b in bit 52. The two sites are 15 and 54. Data beyond
the low 1024 bits can be arbitrary. The count is the entire finite
program, measured in four-tick passes before the six/four loop.

| g | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | A | B | C | D | E | F |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| passes | 5 | 11 | 37 | 55 | 21 | 25 | 43 | 31 | 27 | 75 | 39 | 19 | 15 | 83 | 23 | 13 |

[WatchSelect.lean](../../../Rule30/WatchSelect.lean) proves the table for every
allowed payload. The numbers in `witness` certify either the first alarm
or entry into a permanently silent set after the switch. They do not
occur in the command or word encoding. [WatchDetour.lean](../../../Rule30/WatchDetour.lean)
proves a stronger result for every even count at least four. The switch
enters permanent silence for arbitrary data beyond just 28 bits.

For every listed gate, site 35 starts blank and contains a XOR b at
tick 20. On the four literal inputs, changing a with b fixed changes
exactly that one site of the **entire row** at tick 20. Consequently
this newly computed bit controls all later differences. For opcode 5
the input location 15 contains the complement of the XOR at tick 100.
The autonomous six/four loop then reports exactly for a = 0.

## An arbitrary wait followed by a test

[WatchHold.lean](../../../Rule30/WatchHold.lean) proves that any number m of
ordinary silent passes leaves the full rewritten word and the prepared
continuation at tick 4m. A mark during these passes still triggers the
first alarm. A continuation with two consecutive low pulses tests site
2. On a negative decision a long run of high pulses restores alternating
low bits for every possible higher suffix. One more four-tick pass goes
into the certified silent set. [WatchExit.lean](../../../Rule30/WatchExit.lean)
proves this reset and [WatchRanks.lean](../../../Rule30/WatchRanks.lean) proves
the two finite sets of safe prefixes map to one another forever.

[WatchProgram.lean](../../../Rule30/WatchProgram.lean) loads an opcode and
operands at sites 17 and 18. Higher payload is arbitrary beyond the
low 64 bits. After 13 passes the changing bit at site 2 stores the
result and toggles on every subsequent pass. A test after 13 + 2n
passes gives a first alarm at 53 + 8n or permanent silence. In
[WatchAligned.lean](../../../Rule30/WatchAligned.lean), a few additional high
pulses on the negative branch make even the absolute phase of the left
period independent of n.

## How commands become a finite patch

Each command starts with one low pulse at site 0 followed by the given
number of high pulses. A low pulse either sees a blank at site 1 or
immediately gives an alarm. A high pulse masks site 1 in the update of
site 0. This makes it possible to solve the left side backwards without
knowing any bit of the input. The periodic terminal stream is 0111110111.
[WatchTail.lean](../../../Rule30/WatchTail.lean) proves that each pair of backward
steps can be compiled into just 31 additional sites of the patch, no
matter which pulses are chosen. Any finite command prefix of even
total duration works.

[WatchMachine.lean](../../../Rule30/WatchMachine.lean) proves a full-row
`Simulation` through all command boundaries and excludes intervening
false alarms. [WatchEncoding.lean](../../../Rule30/WatchEncoding.lean) supplies
an `Encoding` with fixed tails. The complete proof chain is imported by
`Rule30.WatchDetour` under `Rule30.Watched.Control`.
