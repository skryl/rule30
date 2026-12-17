# Two Rule 110 updates on a single Rule 30 orbit

[Run two generations](https://rule30.computer/#circuits?demo=growth&mode=twice110&t=213) · [Simulation checklist](https://rule30.computer/#proof?route=simulation)

Duplex is a fixed-depth streaming transducer. It consumes the original
input once. Two lines of physical Rule 30 cells give the first and second
Rule 110 updates, in each case with **active-low** encoding. A physical
zero means a logical one.

The initial row contains the raw input, encoded by a fixed command per
bit. It contains no precomputed update values. The running 15-cell
station has ten possible internal codewords plus a one-bit input pin.
No reader keeps a queue or evaluates a Boolean gate to produce these
two lines. A fixed inversion decodes each output.

The initial stream and a bounded moving register supply this computation.
It does **not** establish arbitrary Rule 110 depth or Rule 30 universality.

For a row extending infinitely in both directions, the
[folded version](../duplex_fold/README.md) emits both
answers for every integer position in a fixed center-out order.

## Where to watch

For an input of length N, omit positions that would need input outside
the word. The two update strings have lengths N−2 and N−4 for N ≥ 5.

| Result at index i | Original input | Tick | Site |
| --- | --- | ---: | ---: |
| First update | i through i+2 | 12i+38 | −9i−19 |
| Second update | i through i+4 | 12i+57 | −9i−28 |

For example, input `00101` gives logical rows `111` and `0`. Its three
first-update samples are at ticks 38, 50, 62. The second-update sample
is at tick 57. In particular the third first-update sample comes five
ticks **later** than that second answer. A construction that rereads
all three physical first-update cells as inputs would require different
timing.

The middle sample is a real point of causal contact. In a diagnostic
rerun, flip just site −28 at tick 50 from zero to one. Seven ticks
later, the physical answer at the same site changes from one to zero.
This intervention changes the second answer in 15 of the 32 five-bit
windows. It does not establish a general replacement interface for all
three logical inputs.

## Replay

```sh
python -m research forward_loom_braid_duplex 00101 --pulse 0
python -m unittest discover -s tests -p 'test_forward_loom_braid_duplex.py'
```

```python
from research.forward_loom_braid.duplex.forward_loom_braid_duplex import board, replay, pulse
bits = "00101110100110101"
seed = board(bits)
trace = replay(bits)
print(trace.raw_first, trace.raw_second)  # Physical samples
print(trace.first, trace.second)          # Fixed inversion
print(pulse(bits))                        # Separate diagnostic run
```

The replay checks the actual Rule 30 commands, moving codewords and
outputs against independent reference updates. It uses the fastest
available orbit runner. The reference function is absent from the seed
generator.

## Installation and transition

Use increasing positions for the low-to-high bits of each integer.

1. Set sites 0 through 14 to `20952 XOR input[0]`.
2. Start y at zero. Process the remaining bits followed by a zero.
   For each bit s, set `y = _evolve((y << 21) | (891422 ^ s), 12)`.
3. Fill −21N through −1 with
   `preload(word(y, 21*N), 12*N, (0,), "auto")`. Both exteriors are free.

At tick 12k the origin J is −9k. Input bit k occupies J. The remaining
14 cells encode a class of the four preceding input bits, with initial
zero padding. The active command is the 21-bit integer
`891422 XOR input[k+1]`, occupying J−21 through J−1. At ticks 12k+2 and
12k+9 the same site J+8 shows the two active-low results. Twelve ticks
after the turn starts, the next station has formed nine sites west.
The next pin and four-bit history are ready to repeat the operation.

## Proof map

The modules `Rule30/ForwardLoomBraidDuplex*.lean` use namespace
`Rule30.ForwardLoom.Braid.Duplex`.

- `Gate` and `Turn` verify every local transition, including all eight
  eastern continuations required by the cone. The raw input pin is
  independently editable before each command.
- `Series` installs one infinite orbit for any input stream.
- `Rows` proves both coordinates and `interval`, the equality of the
  decoded physical second output and two successive applications of
  the Rule 110 local update on any finite interval. The finite patch
  allows arbitrary cells on both sides.
- `Period` proves that eventually periodic input admits an eventually
  periodic western tail. Its period can depend on the input.
- `Pulse` and `Probe` verify all 32 physical intervention responses and
  the `00101` example for every admissible exterior.

An unbounded construction still needs a way to reuse outputs for new
layers without a register or command set specialized to the target
depth. A globally quiet intrinsic halt alarm also remains open.
