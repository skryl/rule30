# A fixed column times the first empty queue

Choose a width of m input pairs and a scan depth k before launch.
One site, **−13**, distinguishes **m+1 possible first alarm times**
and a permanently quiet control for every positive m. Watch every
ordinary tick, starting at zero, for `0001000`. The time from the
earliest possible alarm to the first one actually seen is exactly
663 ticks per source deletion beyond the original input.

The program is the cyclic tag table `(11,00)`. Every input word is
allowed. The same Rule 30 run gives the first generated tape, then
k further scans in sequence. This is a restricted cyclic tag program.
The width and depth determine the size of the installation.

## Try four inputs on the same geometry

Here m = 2 and k = 0. A command index counts deletions from zero.
The seven-tick word is recognizable six ticks after its start.
The spatial detector is `0010101101010` on sites −12 through 0.

| Input | First generated tape | First empty command | First spatial hit | First vertical start |
|---|---|---:|---:|---:|
| 0000 | empty | 4 | 329664 | 329706 |
| 0001 | 00 | 6 | 330990 | 331032 |
| 0101 | 0000 | 8 | 332316 | 332358 |
| 1000 | 11 | never | never | never |

On `0101` site 149 is low at ticks 328644 and 329970, then high at
331296. On separate copies, changing only the low at either earlier
trial produces the corresponding earlier first alarm. The same edit
also works at **any** of the three trials on `1000`. No edits or
scheduled observations are needed to run either empty detector.

## What the encoder knows

Group the input into pairs ab, padding the last missing b with zero.
Write A and B for the counts of high a and b positions. The first
source pass appends `11` for a high a and `00` for a high b, in input
order. If A is zero then all that remains is 2B zeros. Otherwise
each `11` produces `1100` on an even input or `0011` on an odd input.
These four-letter blocks regenerate at the same phase forever.

Install the [population comparison](../../hidden_tile/balance/README.md) at threshold
m+1 on the following word, in order.

1. Write 4m+21km zeros.
2. Copy the string of first coordinates m times.
3. For each pair write ab and fifteen zeros.

The length N is 21m(k+1)+m². The calibration, boundaries and periodic
exteriors depend on m and k alone. Each letter selects one of two
fixed 8,280-cell packets. The encoder never computes A, B or a
halting time. The number of high packets is (m+1)A+B, below the
threshold exactly when A is zero. If it is below the threshold,
the first spatial report is at T = 1224+7140N+1326B. The first
vertical word begins at T+42. Both detectors stay silent at every
tick on all other inputs.

The [source proof](../../../Rule30/CyclicScanCountDate.lean) identifies the
first empty command exactly. [Range](../../../Rule30/CyclicScanCountRange.lean)
constructs a word of length 2m for every possible B and a live
control. [Column](../../../Rule30/CyclicScanCountColumn.lean) proves the
first seven-sample law for **every** strict population comparison,
including near the timing stripe. [Force](../../../Rule30/CyclicScanCountForce.lean)
covers an edit at site 149 at tick 204+7140N+1326i for a trial i
earlier than the unedited return. The first spatial match follows
1,020 ticks later. The first vertical word begins 1,062 ticks later.
The proof includes every window crossing the edit. It makes no
claim for the reverse edit.

## Checking successive writes on the same orbit

Select the last copy of a and the first copy of b from the tenfold
packet representation. Every tenth [Echo](../scan_echo/README.md)
address gives a pair. Let n = 10m(k+1) and shift all Echo dates
by 6936+697n+7140m² ticks. The original output positions are
blank at that offset and hold the first tape 27 ticks later.
A serial scan reads it at site −518−140760km. Two ticks after
each high slot arrives, its next four-letter output can be read.
Later pass s, from 1 to k, uses site −516−140760(k−s)m.
Occupancy marks on the orbit determine which slots supply letters.

On input `1011` at depth two the three simultaneous tape readings
and the three serial readouts agree.

| Write tick | Serial site | Tape |
|---:|---:|---|
| 77343 | −563558 | 111100 |
| 372567 | −282036 | 11001100 |
| 654087 | −516 | 11001100 |

[Records](../../../Rule30/CyclicScanCountRecords.lean) proves the offset and
available time. [Read](../../../Rule30/CyclicScanCountRead.lean) proves the
raw writes and occupancy checks. [Order](../../../Rule30/CyclicScanCountOrder.lean)
separates the scans and bounds the final scan by the earliest possible
spatial alarm for every nonempty input. [Run](../../../Rule30/CyclicScanCountRun.lean)
identifies each individual read with the head after the actual
preceding source deletions. These extra measurements check the run.
The detector uses only site −13.

This construction has arbitrarily many data-dependent dates across
the family. It uses a finite prepared length for each depth. The
pulse measures the input packets that also supply the scans. A
general return path from independently updated queue cells to a
future unbounded scan remains open.

## Replay

```sh
lake build Rule30.CyclicScanCountForce
make hidden_tile_pin orbit_fast
python3 -m research cyclic_scan_count 0101
python3 -m research cyclic_scan_count 0101 --force 1
python3 -m research cyclic_scan_count 1011 --depth 2
COUNT_FULL=1 python3 -m unittest tests.python.cyclic.test_cyclic_scan_count
```

The replay compares the source only after sampling the orbit. The
field `empty_command` always refers to the unedited source. The field
`contacts` gives the diagnostic site through its first high or up to
the edit, taken immediately before that change. A finite replay checks
the trace through the cutoff. Infinite silence follows from Lean.
