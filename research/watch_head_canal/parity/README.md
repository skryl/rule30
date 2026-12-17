# A generated write after two full Queue generations

The detector is **01 at sites 0 and 1 on every tick**. It has no
address, clock, tape or phase input. The fixed cyclic program has
appendants empty, 0, 00, 1. A one at phase zero is the source mark.

For every binary word w, write one block `01b00110` for each bit b
and finish with `0101`. Let L be the length of w and H its number of
ones. The two generations give the following exact trajectories.

* Consuming the 8L+4 input symbols makes 4L+2H+1 zeros then one.
  All phase-zero reads see zero. There are 3L+H+2 nonempty appends.
* Consuming those zeros leaves one. The phase is 1 for even H and
  3 for odd H. The last command writes 0 or 1 respectively.
* At step k = 12L+2H+6 the tape is the one written bit. On the odd
  branch this is the **first mark**. The even branch consumes its
  zero and stays empty forever.

| w | Starting tape | k | Last write | First stationary 01 at separation n = 0 |
| --- | --- | --- | --- | --- |
| Empty | 0101 | 6 | 0 | Never |
| 0 | 010001100101 | 18 | 0 | Never |
| 1 | 011001100101 | 20 | 1 | 1,100,122,488,117,918,731,484,529,340 |
| 11 | 01100110011001100101 | 34 | 0 | Never |

## What is physically tested

All k commands are genuine moving Queue visits at their full
ordinary durations. The table, including its appendant bits, is
present at every strobe. At the end of the last command let T be
the elapsed ordinary time and b = 41(T+5+n), with n any nonnegative
extra separation. The highest differing tap between generated one
and zero is now at b+31. Its physical bit is the written value.
Setting only this bit low in a comparison suppresses all future
alarms. Setting it high on either history produces the alarm.
No edits occur in the ordinary run.

The western strip is fitted in advance for **one inspection**. At
tick T sites b+1 through b+30 carry 0x0BCE4FC8, low site first. The
next cell is the untouched tap. The next five are clear by the
moving Queue law. Every higher cell is free. High launches a
[Canal packet](../overview/README.md) at T+55 and gives the first
stationary hit at **T+55+129(T+5+n)**. Low enters permanent silence
within 44 ticks. The lower exterior has spatial period 533 and the
upper exterior is blank.

## Where the timing comes from

For any cyclic table the encoder sums pop and append durations
directly over the original input, first for its symbols and then
for their individual table entries. It keeps address counters and
does not construct either generated tape. Neither the marked
instruction nor a parity test is an argument. The lower strip uses
an inverse calculation with two upper boundary cells per earlier
tick. The final tap is never requested by that calculation. Every
site on and above the tap ray throughout the run agrees with the
unaltered moving source.

The one-generation and two-generation theorems also work for any
table when at least two commands have been selected. They measure
the head after the selected number of generations. This is a
prepared one-use receiver. It does not find an unknown stopping
generation. For example, starting the four-phase program on 1000
already gives a mark at step zero while the two-generation
receiver stays dark.

The construction is finite and very large. Even w = 1 takes
8,462,480,677,830,144,088,342,528 ordinary ticks to finish the
append. The times above are calculated by the proved formulas.

Import [WatchHeadCanalParityWrite](../../../Rule30/WatchHeadCanalParityWrite.lean).
In Sentry.Canal.Latch.Parity use `live`, `finalMove`, `writesBit`,
`tap`, `contrast`, `decision`, `first` and `outside`. The general
results are `Scan.generation` and `Scan.Rounds.exact`.

## Independent replay

Run `python -m research watch_head_canal_parity 1 --physical`. The first
lines check the parity example algebraically, and the switch check
covers all continuations beyond its 36 sites.

The physical comparison uses the smaller one-rule program (1)
on tape 01. It selects one complete generation. The final command
writes 1 at tick 1,580, the local packet forms at 1,635, and the
stationary pair first reports on tick **206,100**. The comparison
changes only the written tap. It reaches permanent lock at tick
1,624. The replay constructs the finite patch by solving one byte
at a time to the west from the two boundary values, and checks the
result by a separate ordinary forward run through every detector tick.
