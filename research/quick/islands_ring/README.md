# A repeating source queue and a stationary report

Watch **00001 at sites 1 through 5 on every tick**. For one six-phase
cyclic tag system, this reports exactly once per marked command on
every finite binary tape. It keeps working past the first report.
Some inputs report infinitely often. Other inputs stay silent forever
while the source keeps consuming and replacing symbols.

[QuickIslandsRingChange](../../../Rule30/QuickIslandsRingChange.lean) imports
the proofs in `Rule30.Quick.Islands.Ring` and `Ring.Tag`. They use
the stationary register from [Islands](../islands/README.md), two silent
reset operations and a period-17 terminal readout.

## Two inputs differing in one bit

Repeat `110000` m times and append `1b0000`. Each earlier block
produces two ones at the back of the source queue. When those ones
are consumed, both miss the marked phase. The corresponding pair of
physical tests both fail. The write after the first test switches the
register on and the write before the second switches it off.

* When b is one, the last block does the same thing. The queue runs
  forever with no marked command. The detector never fires.
* When b is zero, the final write switches the register on and leaves
  it on. The first mark occurs at command `24m+17`, counting from
  zero, with another mark every six commands forever. The detector
  fires at `cutoff+26` and `cutoff+33`, then repeats both reports
  every 17 ticks.

The second input admits a one-cell test of the write. Invert site 7
at `ready+720·6m+540`, sixty ticks into the final active write. No
report has occurred yet. This edit suppresses all reports forever.

## Source program

Begin at phase zero. Each command removes the head symbol and
advances the phase modulo six. A zero writes nothing. Let U be
`000` and V be `001000`. On a one, append VU at phase zero, UV at
phase one and V at phases two through five. Mark a **one at phase
five**. Each one writes one new one. The number of ones stays
constant, so exactly the all-zero tapes and the empty tape exhaust.

For an input of length n, consider the payload written by the first
n commands. Count direct phase-five marks during the initial scan.
If n is nonzero modulo three, the generated ones and all their
descendants miss phase five. Otherwise, every payload one reaches
phase two or five. A three-zero shift in a phase-zero appendant
comes after its one and a shift in a phase-one appendant comes
before its one. The parity of shifts up to the current one selects
its phase.

After the payload, at command `final = n + length(payload)`, the
queue in the aligned case contains one copy of V for each original
one. When nonempty, this queue repeats after six commands. Its
marks occur at offsets 2 modulo six exactly when `final % 6 = 3`.

## Installation and timing

The left background has period 816 and the right background is
blank. The finite patch begins at `1−width` and ends at site 10,
where `width = 3608 + 34560·(5n+3)`. All operations are installed in
the initial row. Each operation occupies 240 ticks and depends only
on the length, position and at most one raw input bit.

1. Switch on, test each original phase-five one, then switch off.
   The possible direct report for position i is at `240·(i+1)+77`.
2. Set the register on every one, holding it on zeros. Retain the
   result when `n % 6 = 3`, otherwise reset to zero. This finishes
   at `ready = 240·(2n+3)`.
3. Give each position three slots. On a one with n divisible by
   three, switch before the test at phase one, test at every phase
   and switch after the test at phase zero. Other slots hold.
   The possible report is at `ready+720·i+317`.
4. At `cutoff = 240·(5n+3)`, begin a common readout. A 23-tick
   transition leads to a periodic drive. The exact traces of all
   five sites repeat every 17 ticks from local tick 29 onward.
   From this stage onward the detector reports twice per period
   when the register is on and stays silent when it is off.

A strictly increasing comparison clock matches every source step to
a physical row. The installation and the detector are independent
of that clock. The finite scan computes a parity and the periodic
readout uses the stored result. This construction supplies no new
independent source operands after the scan. It covers the specified
cyclic program.

## Two successive edits long after the scan

For any run entering the silent periodic readout, choose any k.
At local tick `37+17k`, optionally invert site 2. One tick later
optionally invert site 3. Neither edited row fires. Equal choices
restore the entire ordinary row on the second tick. Unequal choices
give reports at offsets 5 and 12 modulo 17 from the second tick
forever. These edits are a separate diagnostic. The ordinary
simulation has no external controls.

## Replays and proof entry points

```sh
python3 -m research quick_islands_ring 100001
python3 -m research quick_islands_ring 110000100000 --suppress --full
python3 -m research quick_islands_ring 110000 --late 3 1 0
python3 -m research quick_islands_ring 110000 --late 3 1 1
python3 -m research quick_islands_ring --all 9
```

The default replay uses the exact finite cone of the detector.
`--full` builds the entire initial patch. The exhaustive check compares
the detector with a literal FIFO for all 1,023 tapes through length
nine. Lean supplies the unbounded results.

| Lean result | What it checks |
| --- | --- |
| `Ring.pins`, `Ring.blink`, `Ring.crossing`, `Ring.compare_forever` | Exact five columns through transition and cycle, report times and late edits |
| `Ring.compiler`, `Ring.reverse` | Finite scripts with periodic readout, reversal by one edited write |
| `Tag.conserved`, `Tag.repeating`, `Tag.classified` | Source lifetime, recurrent queue and all marks |
| `Tag.observe`, `Tag.exact`, `Tag.unlimited` | Every physical report and correspondence with source commands |
| `Tag.encoded`, `Tag.sim`, `Tag.initial`, `Tag.functional`, `Tag.certificate` | Uniform installation and a full-row simulation for every binary tape |
| `Tag.all_marks`, `Tag.all_reports`, `Tag.suppress`, `Tag.late` | The paired family and edit diagnostics |
