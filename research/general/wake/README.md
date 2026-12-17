# Five hidden bits in a Rule 30 packet reader

The ordinary [bit reader](../packets/README.md) can report **1 at every checkpoint**
while 234 cells immediately to its right record the last five inputs.
Ten ticks after each checkpoint, sixteen sites show every Boolean function
of the latest pair. Two later gates read computed values and combine them
with the next packet on the same Rule 30 orbit.

[Try the sixteen gates](https://rule30.computer/#circuits?demo=wake&bits=1101&k=2&t=1102) ·
[Flip a NAND result](https://rule30.computer/#circuits?demo=wake&bits=1101&mode=nand&k=1&t=1097) ·
[Replay in Python](wake.py) · [Read the Lean proof](../../../Rule30/Wake.lean) ·
[Inspect the original packets](../../../docs/packets.json)

## Try it

Start the bit reader in state 1. Send five `hold` packets to initialize
the extra memory, then use `hold` for 0 and `set` for 1. Both preserve
the ordinary register. The Python replay handles initialization and
evolves one physical seed. The input selects packets only at tick zero.

```sh
python3 -m research wake 1101
```

```text
 tick   site  bit  history  next   NAND→out  right→out
  780   -440    1    00000  set      1→0        1→1
  936   -528    1    00001  set      1→0        0→0
 1092   -616    1    00011  hold     0→1        1→1
 1248   -704    1    00110  set      1→0        1→1
 1404   -792    1    01101  hold     1→1        0→1
```

Read each row from left to right. The history contains the newest bit on
the right. The arrows connect a computed cell to a later cell that also
uses the pending packet. For instance, at tick 1092 the latest pair is
`11`. Its NAND is 0. The pending `hold` supplies a 0 to the second NAND,
which outputs 1. The last line uses the next `hold` from the repeating
left background. The right background is blank.

## Where the data lives

After the five warm-up packets and `k` data packets, the checkpoint is at
tick `t = 780 + 156k` with first register site `j = −440 − 88k`.

* Sites `j` through `j+10` still spell `00001000010`, the encoding of 1.
* Sites `j+11` through `j+244` distinguish all 32 possible histories.
  The next packet `c` updates the five-bit integer `s` to `(2*s+c) % 32`.
* Ten ticks later, sample site `j + 10 + TAPS[f]` for gate `f` in
  [wake.py](wake.py). For the last two inputs `a,b` in arrival order,
  the answer is bit `2*a+b` of `f`, counting from its least significant bit.
  All sixteen answers coexist in the same row. For example, `f=7` is NAND.

The two links below operate every packet clock. Each time and site is
relative to that same checkpoint. The input `c` is the next packet.

| Source | Value u | Destination | Result |
| --- | --- | --- | --- |
| Tick t+10, site j+61 | NAND(a,b) | Tick t+161, site j+40 | NAND(u,c) |
| Tick t+11, site j+60 | a OR NOT b | Tick t+179, site j+62 | u OR NOT c |

The second link sends a computed result **two physical sites to the right
in 168 ticks**. Choosing `set` makes both destinations sensitive to their
source. How do we know? We can separately test the two possible values
of just that source cell, leaving every other cell alone. With `set`,
flipping that cell flips the destination. In both tests the ordinary
register and every unread packet survive intact at the next checkpoint.
The actual replay runs without those test edits.

## What the proof covers

[Wake.lean](../../../Rule30/Wake.lean) checks the 32 encodings and their 64
transitions with the existing [packet invariant](../../../Rule30/Packet.lean).
The known region can end immediately after the 245-cell word. Any
continuation beyond that boundary works. Induction extends the finite
checks to arbitrarily long programs.

| Lean theorem in `Rule30.Packet.Wake` | Guarantee |
| --- | --- |
| `warm`, `original`, `unchanged` | Ordinary initialization and a visible register that stays at 1 |
| `valid`, `distinct`, `five` | The extra cells encode the latest five inputs |
| `compute`, `every_clock` | Simultaneous gates and both downstream links on the unmodified orbit |
| `nand_read`, `right_read`, `protected_reader` | Single-cell causal tests and preservation of the original reader |

There is also an exact, slow way to reread a finite sequence far to the
right. For the pre-initialized 245-cell encoding and a blank right tail,
`echo` gives a common time and space translation of any multiple of
`2^(244*K+194)` for all gate samples through checkpoint K. This follows
from [periodicity in the moving frame](../../../Rule30/Cascade.lean).

## How much can you read back?

**A larger fixed window.** Python also checks windows for histories
of six through thirteen bits. These larger transition graphs allow
several physical words to encode the same history. The verifier starts
with the ordinary seed and follows both commands from every reachable
word. It rejects inconsistent history labels and checks that the word
after a shift is independent of all cells farther right. Where the
three-tick bound is too conservative, the checker tries groups of one
to four ticks, exhaustively testing the relevant right extensions.

```sh
python3 -m research wake --scale 13
```

With 16 initial holds, 790 cells including the visible register encode
8,192 histories in 66,208 physical words. These larger graphs have
Python checks. The Lean transition proof covers the five-bit graph.

The largest graph has an exact limit on feedback. After **any 20 common
packets**, every pair of reachable 790-cell words has merged. Some
19-packet suffixes still distinguish earlier states. The verifier starts
by giving each word its own class. At each step it groups words whose
`hold` successors share a class and whose `set` successors share a class.
After 19 steps two classes remain. After 20 there is one. This bound
applies only to this window and these commands.

**A growing record.** A larger sample taken at the last gate read
preserves the entire sequence of previous gate values. After `k` data
packets, take the `1220 + 244k` cells starting at `j+21` at tick `t+10`.
The decoder needs only this final block.

```sh
python3 -m research wake --archive 1101
```

The result lists all sixteen gates in order from gate 0 to gate 15,
newest row first. To step back one packet, discard the leftmost 244
cells and apply 156 inverse scans, each from right to left. Each scan
uses the two previously reconstructed cells. Repeating this process
recovers every gate row. Gate 10 is the latest bit, so the input itself
can be recovered. This works for arbitrary finite histories by
`pop_archive`, `read_archive` and `archive_separates` in Lean.

These scans run in the external decoder. Rule 30 has no demonstrated
way to invoke the decoder or write those values back into unread packets.
A construction for universality still needs a way for computed results
to control future work using unbounded memory.

## Reproduce the checks

```sh
python3 -m research wake --verify
python3 -m research wake --code
python3 -m unittest discover -s tests -p test_wake.py -v
lake build Rule30.Wake
```

The Python verifier reads the original `bit` entries from
[packets.json](../../../docs/packets.json). The `--code` option reproduces the
numeric cases of the Lean state table. The tests also use an independent
scalar light cone for the single-cell interventions.
