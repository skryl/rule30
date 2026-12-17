# Fourteen moving taps test every raw Track command

For the [eight-phase Track family](../../../Rule30/DoubleRelayBobbinTrack.lean),
one test of **fourteen Rule 30 cells** distinguishes empty from
nonempty at every genuine command, including the middle of a pass.
The number of cells is independent of the program word, the input,
the command number and the running time. The test still needs the
address and time of an authenticated launch. These taps can be far
apart. A stationary alarm remains open.

## Which programs

Let X(b) be a unit word of length eight with its one at position b,
counting from zero. Y(b) moves that one two places to the right.
Extend X and Y by concatenation. Put Z = 0000. Any nonempty binary
word P gives the following cyclic appendants in order.

| 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Y(0) Z | Y(1) Z | X(0) | X(1) | Y(0) Z | Y(P) Z | empty | empty |

Start at phase zero on X(w). The [transducer proof](../../../Rule30/DoubleRelayBobbinWeaveCompiler.lean)
describes the computation every two sweeps. The readout also covers
the individual steps in between.

## Gap invariant

Every complete nonempty appendant starts with at most three zeros,
has at most twelve zeros between successive ones, and ends with at
most nine zeros. The same bounds hold for the initial records.
Concatenating two such blocks keeps the bound, since 9+3 = 12.
[Deleting leading cells](../../../Rule30/TrackSignalLegal.lean) preserves the
interior and final bounds. These are the only bounds the test needs.

Write B for the [bijective binary body](../../../Rule30/CompassQueueBinary.lean).
Its empty value is zero and B(bu) = 1+b+2B(u). A nonempty tape
starting low has odd body. A tape starting high with z subsequent
zeros before the next high or the end has exactly z+1 trailing zero
bits in B. Thus [B is zero modulo 16384](../../../Rule30/TrackSignalLow.lean)
if and only if the tape is empty.

## Physical comparison

On the moving binary clock, command j with current tape u has
absolute age 2^j (2B(u)+5). Compare its row with a reference on
the **same orbit** at the empty age 5·2^j modulo 2^(j+15).
The clock provides a future representative of that residue.

Inspect taps j+1 through j+14. If B(u) has exactly r trailing zero
bits then the two ages first differ at bit j+r+1. The corresponding
tap is their rightmost difference. That difference survives any
common wait in the moving frame. If the queue is empty all fourteen
agree, even after that wait. See [Taps](../../../Rule30/TrackSignalTaps.lean)
and [Result](../../../Rule30/TrackSignalResult.lean).

The [route proof](../../../Rule30/TrackSignalRoute.lean) uses the existing
moving transition relation to identify legitimate launches. That
relation still reads the moving queue. Reading arbitrary ticks
without this check can give spurious reports. The fourteen-tap
bound applies only to the final comparison.

## A recurrent control

For a concrete contrast fix P of length 5·2^s with bit 2·2^s set.
An input of length 5·2^n selects its bit at position 2·2^n.
A low bit produces the one-letter word 0, which drains. A high bit
produces P, which returns to itself every s+2 transducer turns.
[Anchor](../../../Rule30/TrackSignalAnchor.lean) proves this for all s and n.

```sh
lake build Rule30.TrackSignalResult
python3 -m unittest discover -s tests -p test_track_signal.py
python3 -m research track_signal 10110 10111
python3 -m research track_signal 10110 10011
```

The tests run individual source commands for all nonempty program
words through length three and inputs through length four, capped
at 300 commands. A separate native check tests all fourteen possible
first differences and an empty reference at five delays on a
one-bit Rule 30 seed. That replay isolates the clock comparison.
It does not install a full Track program.
