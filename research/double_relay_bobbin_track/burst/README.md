# Repeated halt signal on the eight-phase Track table

The existing [Track compiler](../overview/README.md) has a long
halt-specific sequence even before its final three highs. Keep its rules
unchanged. At each invocation of command four, sample the actual popped
bit. Look for **41 B + 2 consecutive highs** on this subsequence, eight
commands apart. This is equivalent to halting on every legal compiled
input. The fixed Script interpreter uses B = 4096 and 167,938 samples.

On Rule 30 each such high corresponds to a **low** at one authenticated
moving contact. The contacts occur in increasing time order. The observer
uses the existing Queue restarts and the command phase. Eight is the gap
in cyclic-tag commands. Physical dates and sites vary. This gives a finite
repeated signal with a selectable loss budget. It leaves a stationary
self-timed sender open.

## Exclusion throughout every nonterminating run

Only the primary generation of a substitution turn can fire command
four. Every other primary generation has high phases zero or one.
Intermediate generations have high phases two, three, six or seven.
In particular a run of command-four highs cannot bridge a generation
boundary. The run therefore reads consecutive low letters of one binary
substitution input.

The odd-index half of that input is the selected projection. A live
projection consists entirely of frames with one high at offset strictly
below B/2 and total length at most 20 B + 1. Its longest possible low
interval has length at most 20 B + B/2. An interval of 41 B + 2 binary
lows would supply at least one more low than this in the odd-index half.

## Repetitions and missed dates

At halt, if the terminal representation has V frames, the stop projection
is exactly 8k + 1 low bits for some k ≥ V times the table capacity.
The end marker accounts for the extra one. Every live controller pass
at least doubles the frame count. After 20(8k + 1) more commands, the
next substitution turn gives **4k + 1** command-four highs, each eight
commands after its predecessor. This particular run is guaranteed.
Some valid triggers can occur earlier on a terminating computation.

For a controller input of length L, optional d leading inert frames give
at least 3(d + L + 1) disjoint detector windows. Suppressing fewer than
this many observations still leaves a whole window. Suppression is
external to the dynamics. It cannot alter the row, its clock or the
queue. The loss set may be an arbitrary list of actual Rule 30 tick
dates. Each date can remove at most one contact because distinct openings
give strictly increasing dates. To guarantee any chosen finite budget r,
the Script specialization prepends floor(r/3) inert frames. No advance
knowledge of the runtime, result or missed dates is required.

## Reproduction

```sh
lake build Rule30.DoubleRelayBobbinTrackBurstFixed
python -m unittest discover -s tests -p test_double_relay_bobbin_track_burst.py
python -m research double_relay_bobbin_track_burst
python -m research double_relay_bobbin_track_burst --late --padding 1 --misses 8
```

The literal eight-rule replay shares repeated appendant strings and
compares the scanner with a direct queue on 200 short random cases.
For the one-letter halting controller, B = 16 and the threshold is 658.
The first detector window starts at command 10,504,100. The guaranteed
late train starts at 740,095,500 and contains 4,377 hits. The first
empty tape is at 740,270,560. The live broadcast control's first pass
gives a longest run of 573 in 17,870,560 commands. The optional
`--late` cutoff tests survival in the guaranteed suffix only. The default
detector scans the entire trace. Tests also check a terminating two-counter
program with up to 100 million extra frames using exact compressed replay.

The Lean entry points under `Rule30.DoubleRelay.Bobbin.Track` are
`Burst.isolate`, `Alphabet.burst_sound`, `Alphabet.burst_tail`,
`Burst.from_tail`, `Burst.survive`, `Alphabet.burst_protected`,
`Alphabet.burst_train`, `Fixed.burst` and `Twin.Fixed.burst`.
Under `Rule30.DoubleRelay.Bobbin.Script`, see `burst`, `train` and
`tolerate` for the fixed table with the script on the tape.
