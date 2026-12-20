# A returned physical bit decides the next counter branch

The [persistent latch](LATCH.md) is a separate variant. It keeps a
single input comparison available indefinitely and repeats an
accepted alarm forever without repeating any operand tests after H.

Choose a finite two-counter table, a starting label, natural operands
X and Y, and a bound H. One finite Rule 30 installation gives the
alarm history through H. The same horizontal word and single-column
word work for every input. Both detectors test every tick starting at
zero. The west exterior has period 101 and the east is blank.

If the first HALT is at step j ≤ H, the detector rings once per
stage from j through H. There are no other matches, even after the
last stage. Increasing H preserves the dates already assigned. Before
each stage the previous physical decrement bit appears in inverted
form at site 4653. The compiler **omits the preceding instruction's
operand test** from every candidate in this stage. The bit is needed
to follow the correct exit.

**The horizon is still an installation parameter.** An existential
choice of a different row for each H does not prove universality.
The western program can include many copies of earlier input tests.
The only mutable register in this construction is a three-bit packet.

## An example with a physical switch

[Dudenhefner's example 3](../../../Rule30/TwoCM.lean) starts with
a conditional X decrement. If X is positive, it takes one unit and
jumps out of the program. Otherwise it enters an increment and
decrement loop. Use H = 1 so the second stage can report the exit.

| Tick | Physical event | X = 0 | X = 1 |
| ---: | --- | --- | --- |
| 128999 | Initial contact at 4653 | 1 | 1 |
| 695370 | First result at sites 4, 6, 7 | 011 | 111 |
| 824369 | Returned bit at 4653 | 1 | 0 |
| 1251666 | Second result at 4, 6, 7 | 011 | 100 |
| 1252631 | Horizontal and vertical match start | absent | present |
| 1252957 | High at site −850 | present | missing |

The first stage has two input-dependent tables, one for each
polarity of X > 0. The entire second stage has **zero** operand
queries. Its two candidate paths are the zero exit followed by
increment and the debit exit followed by HALT.

    X > 0 threshold  ──┐
                       ├──► packet 011 or 111 ──► site 4653 ──► increment or HALT
    X = 0 threshold  ──┘                          tick 824369

Flipping only site 4653 after sampling tick 824369 reverses the
outcome in either direction. This edit is a diagnostic on a copy.
Ordinary runs receive no changes. The detector needs no clock
predictions, path addresses or sign comparisons.

The [general one-site theorem](../../../Rule30/BobbinRelayCounterSwitch.lean)
and [table-specialized version](../../../Rule30/BobbinRelayCounterCompactSwitch.lean)
allow two starts to agree for j steps before a conditional and then
take opposite exits. If the alternate successor is unconditional,
putting the alternate bit into the original run produces the alternate
next alarm decision while keeping the remaining tape unchanged.

[An arbitrarily late switch](../../../Rule30/BobbinRelayCounterDelay.lean)
uses one fixed four-instruction CM2 program. Drain Y, branch on X,
loop forever if X was zero and exit if it was positive. At H = Y + 2,
the diagnostic determines exactly whether there is a report anywhere
in its future and the one date on which that report may start.

## How the compiler works

Stage j checks possible paths of length j + 1. A path gives the
label, displacement from the input and proposed next edge for every
step. At earlier steps, candidate edges require a table flag and a
signed operand threshold. At the penultimate edge the previous
decrement bit replaces its operand threshold. The last edge supplies
the next bit or the HALT result.

The loader builds this list from possible paths. It never asks for
the actual path of the given operands. An old threshold can return
in later stages or several candidates. Each operand-dependent map
reads a single threshold at its logical launch. The inverse loader
can mix several controls into an initial cell.

| Register | Meaning |
| --- | --- |
| 0, 1 | Previous decrement bit, retained on a failed check |
| 5 | Current proposal still passes |
| 2, 3 | Winner saved with next bit 0 or 1 |
| 6 | Winning instruction is HALT |
| 4 | Released HALT, reserved until the last map of each stage |
| 7 | Used with 3 outside the scan to carry the result back to the switch |

Each map takes 69,537 Rule 30 ticks. If the first j + 1 stages
contain N maps, the stage-j alarm can start only at 69,537 N + 965.
The missing high, when present, follows 326 ticks later.

There are two implementations.

* The [generic](../../../Rule30/BobbinRelayCounter.lean)
  [scan](../../../Rule30/BobbinRelayCounterScan.lean) receives table
  flags as well as signed operand flags. Its [schedule](../../../Rule30/BobbinRelayCounterStage.lean)
  depends only on label count, entry and depth.
  [The alarm theorem](../../../Rule30/BobbinRelayCounterAlarm.lean)
  covers both detectors. At the prescribed end of each candidate's
  test, sites 4 and 7 are both high precisely on the unique winning
  path. This [scheduled observation](../../../Rule30/BobbinRelayCounterTrace.lean)
  is useful for checking configurations.
* The [specialized compiler](../../../Rule30/BobbinRelayCounterCompact.lean)
  removes proposals that contradict the fixed program, then keeps
  only the strongest lower and upper threshold per operand. The
  reduction preserves the entire stage result for either incoming
  bit. At stage j at most (j + 2)(j + 3)/2 candidates survive. Each
  uses at most four thresholds and two fixed maps. With n = H + 1 the
  [total number of maps](../../../Rule30/BobbinRelayCounterCompactStage.lean)
  is at most (n + 1)(n + 2)(n + 3) + 4n − 6, independent of the
  label count. If N maps are used, the [finite width](../../../Rule30/BobbinRelayCounterCompactAlarm.lean)
  is at most 10,817 + 709,278 N cells.

## What agrees with the five-rule Bobbin computation

The [source compiler](../../../Rule30/BobbinLogicReturnProgram.lean)
represents one CM2 instruction by 50 five-rule FIFO sweeps.
The [alignment proof](../../../Rule30/BobbinRelayCounterSource.lean)
uses the winning path to recover the label and both counters before
and after every CM2 step. These identify the exact FIFO bank contents
at source sweeps 50j and 50(j + 1) within the bound. The physical
alarm is equivalent to exhaustion of that bounded source.

This matches CM2 checkpoints. It does not realize each intervening
FIFO command in Rule 30. The full counter values require a scheduled
path readout plus the original operands. Only the alarm works directly
as a fixed local detector. A single finite encoding with indefinitely
renewable data and control remains open.

## Reproduce

    make orbit_fast preload_fast
    lake build Rule30.BobbinRelayCounterCompactSwitch
    python3 -m unittest tests.python.bobbin.test_bobbin_relay_counter
    python3 -m research.bobbin.relay.bobbin_relay_counter branch 1 0 1 --scan
    python3 -m research.bobbin.relay.bobbin_relay_counter branch 1 0 1 --scan --flip 1
    python3 -m research.bobbin.relay.bobbin_relay_counter branch 0 0 1 --scan
    python3 -m research.bobbin.relay.bobbin_relay_counter branch 0 0 1 --scan --flip 1
    python3 -m research.bobbin.relay.bobbin_relay_counter drain 1 8 10

The [replay](bobbin_relay_counter.py) runs the specialized generator.
Without a physical flag it checks the finite map sequence only.
`--physical` evolves a single orbit in the native runner.
`--scan` also checks every vertical window through the release and
return to stock. The default inverse loader materializes only the
exact observation cone. `--full` constructs the full periodic patch.
`--flip j` toggles the raw contact at stage j in a separate run.
