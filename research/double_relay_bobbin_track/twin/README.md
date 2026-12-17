# Two counters with nine Track letters per label

A finite program with `n` instruction labels determines a Track controller
with exactly `9n` letters. Its table is independent of the counters and
run time. At the controller level, one local round increments a counter,
two rounds implement either branch of a decrement, and one round on a
halt label empties the tape. Every live letter writes one or two letters.

`Rule30.DoubleRelay.Bobbin.Track.Twin.compact_correct` proves that every
nonempty controller round is legal and that eventual emptiness is
equivalent to halting of the two-counter program. This is the controller
part of the construction. The translation to the eight-appendant source
and the physical moving observation are separate claims.

## A parity test from a single separator

Both banks store both registers. A bank has exactly `2^x` live X letters
and `2^y` live Y letters. Their order and the number of inert letters
are unrestricted. Every cell carries the program label. At an instruction
boundary the tape has the form

```text
left bank | separator | right bank
```

An increment doubles each selected letter, leaves all other multiplicities
alone, and changes the program label everywhere.

For a decrement the selected letters toggle a running parity, initially low.
Such a letter stays active if the parity **after** that toggle is high.
Otherwise it becomes inert. Every bank letter is marked as held. The
separator stores the current parity as a report. The total number of
toggles is even, as required by the prefix operation.

* A positive counter gives even multiplicity in each bank. Both scans
  start low, exactly half the selected letters survive in each bank and
  the report is low.
* A zero counter gives one selected letter in each bank. The left one
  survives. The right one becomes inert because its bank starts high.
  The report is high.

Only the report can raise the next broadcast. It selects the branch for
every held letter and restores an ordinary separator. A high report also
writes one fresh selected letter immediately to the right of the
separator. Both banks now have one selected letter again. This repair
allows discarded positions to remain present, as required by the Track
compiler.

The nine letter numbers at label `q` start at `9q`. In order they are X,
Y, inert, separator, held X, held Y, held inert, low report, high report.
`Twin.decode` recovers the label and both counters from every reachable
instruction boundary. It counts both copies of each register, divides by
two and takes the integer base-two logarithm.

## Cost and replay

The direct encoding starts with `2*(2^x + 2^y) + 1` controller cells.
Its size is exponential in the register values. An increment from value
`a` adds exactly `2^(a+1)` cells. A positive decrement preserves the width
and a zero test adds one. In
`Rule30.DoubleRelayBobbinTrackTwinLive`, `Live.measure` gives the cumulative
width and the state at each live instruction boundary. If the first halt
label is reached after `n` instructions including `d` decrements,
`Live.first` gives first emptiness at controller round `n+d+1`.

```sh
python3 -m research double_relay_bobbin_track_twin --x 2 --y 0 --passes 11
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_twin.py
```

The example transfers X to Y, then tries to decrement Y. Starting at
`(0,2,0)` it reaches the halt
label in ten controller rounds and empties on round eleven. The
symbolic replay stores repetitions as shared subtrees and reads bank
counts from the packed binary output. It can therefore check the much
larger input `--x 100 --y 80 --passes 9` without materializing the
exponentially many cells. Controller rounds, binary sweeps, and cyclic
tag commands have different costs.
