# An all-input marked cyclic tag program with parity memory

The cyclic tag program has appendants **00, 11, empty, empty**, starting
at slot 0. Reading a one in slot 2 is the marked event. The empty input
is silent. `ForwardLoom.PairRead.exact` proves for **every binary input**
that the event is reachable exactly when the fixed word **0011** occurs
at sites **−2 through 1**. The detector checks all ordinary Rule 30
ticks. `timing` gives the exact first hit at 43472n+16 for length n and
rules out every hit on a negative input.

## Two literal scans

The finite patch uses the three-state [Switch](../switch/README.md)
controller. The initial register depends only on n modulo four. A
literal bit, its index modulo four, the scan number and the parity of n
specify each command. The installer does not count the ones, generate
the output tape, or run the source. The command layout uses inverse
preparation. The physical orbit carries a compressed decision state,
without claiming a full queue simulation.

After one input pass the source holds a sequence of pairs 00 and 11.
Each pair advances the slot by two. A 11 starts an immediate marked
read in slots 1 or 2. At slot 0 it appends 0011. At slot 3 it appends
00. Consequently a pass with no mark leaves either all zeros or copies
of 0011. A nonempty list of those copies marks from slot 0 and cycles
forever without marking from slot 2.

On the first scan the physical register holds A for an already detected
mark. B and C distinguish the safe and unsafe starting slots for the
next 11 pair. Each emitted 00 exchanges B and C. Each emitted 11 takes
B to C and C to A. The input's own slot-2 ones also set A. On the
second scan of an even-length word, a slot-1 one changes B to A.
This tests the nonempty final 0011 case. `classification` relates the
result to the actual cyclic tag orbit, including odd lengths and the
permanently unmarked cycles. `prefixState` locates the two state sites
after any first-scan prefix.

## Earlier generated writes matter

For free bits w, place b000 for each b in w, then 0100. The first
source pass appends 00 once per earlier one and ends with 11. If h
is the number of those ones, the generated 11 reaches the head at
source tick 4|w|+4+2h. Odd h places it at slot 2 and marks. Even h
places it at slot 0 and reaches the nonempty four-step cycle
(slot 2, 0011) two steps later. `written`, `exposed`, `loop` and
`returnCycle` give these source facts.

For **each** split w = uv, at ordinary tick 1248|u| a single physical
site holds the parity of the ones in u. Its position is given by
`sensor u v`. It is two sites above the current register cut. The
ordinary unedited alarm reports the parity of the full w. In a separate
diagnostic, flipping only that site at that time reverses the final
answer, with the same unbounded suffix v and the same all-time detector.
`witnesses` proves all three statements. This uses a new propagation
certificate for the actual perturbed ten-cell window. No edit is made
in the encoding or in the positive or negative theorem.

## Replay

Import `Rule30.ForwardLoomPairSignal`. The files beginning with
`ForwardLoomPair` from `Source` to `Signal` include the source proof,
alarm and diagnostic. The Python checks compare the literal scans,
the independent cyclic tag dynamics and samples of Rule 30.

```
python -m research forward_loom_pair 10000100 --register-only
python -m research forward_loom_pair 0100 --edit 0
```

The second trial turns the silent 0100 cycle into a first hit at
173904. Replay uses an exact finite light cone. The permanent exclusions
are Lean theorems. This target concerns marked reads. The construction
does not identify marked reads with tape exhaustion or address
universality.
