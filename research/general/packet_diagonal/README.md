# A programmable moving boundary

The diagonal transducer admits an exact two-state computation on four
228-digit command words. For a cyclic program, the register is the low
bit of the **last nonperiodic digit**. At each checkpoint it chooses a
bit farther into the periodic suffix. The chosen bit determines the
next register and how far the boundary moves. A single Rule 30 orbit
performs all the updates.

The proof is in Lean under `Rule30.Diagonal.Packets`. Import
`Rule30.PacketWindow` for all the results below.

## Watch the boundary

```sh
python -m research packet_diagonal 1 --count 6
python -m research packet_diagonal 0132 --initial 1 --count 8
python -m unittest discover -s tests -p test_packet_diagonal.py
```

The replay checks every displayed step against direct Rule 30 evolution,
the diagonal transducer and a separate finite-word recurrence. Command 1
negates its input. Starting at 0 gives these successive checkpoints.

| Stage | Diagonal scan | Command cut | Last nonperiodic digit | Register | Next boundary |
|---:|---:|---:|---:|---:|---:|
| 1 | 84 | 230 | 226 | 1 | 458 |
| 2 | 168 | 458 | 458 | 0 | 682 |
| 3 | 252 | 686 | 682 | 1 | 914 |
| 4 | 336 | 914 | 914 | 0 | 1138 |

The finite replay obtains the last mismatch by comparing digits one
period apart. The proof quantifies over the entire infinite suffix and
rules out **every** positive period one digit earlier.

## The local rule at the boundary

Write a digit as `2a+b` and use zero-based indexing. A diagonal scan
reads left to right, starting with carry 0. The next digit equals
`-d`, `d+1` or `3-d` modulo 4 for incoming carry 0, 1 or either
of 2 and 3, respectively. The output becomes the new carry. Write
`T` for one scan.

Given a tape `u`, call position `j` its boundary if the suffix starting
at `j+1` is periodic and the suffix starting at `j` admits no positive
period. This index is unique. For the checkpoints described here, let
`x` be the low bit of `u[j]`. Compute

```text
y = high(u[j+74])  if x = 1
    low(u[j+125])  if x = 0

j' = j + 228 + 4x - 4y
```

Then the boundary of `T^84 u` is exactly `j'` and its digit is
`2+y`. Thus the distance is 224, 228 or 232. This rule takes only the
current boundary and two possible relative read positions. It needs
no knowledge of the period, the program or the stage number.
See `Frame.advance`, `autonomous` and `period_one`.

## The four words and the invariant

A command `c` stores two independent alternatives. It sends `x` to
bit `x` of `c`, with the low bit numbered 0.

| Command | On 0 | On 1 | Action |
|---:|---:|---:|---|
| 0 | 0 | 0 | Clear |
| 1 | 1 | 0 | Negate |
| 2 | 0 | 1 | Hold |
| 3 | 1 | 1 | Set |

The words are explicit in `letter` and in `packet_diagonal.WORDS`.
Pack the corresponding 456 physical cells from `Forward.packet`
with the leftmost site in the low bit. Place a 1 at bit 456. To find
digit `i`, apply `H(r) = r xor ((r >> 1) or (r >> 2))` exactly
`i mod 12` times, then read bits `455-2i` and `456-2i` as the high
and low digit bits. Every word begins with 3. The first alternative
is the low bit at 125 and can affect only positions 124 through 182.
The second is the high bit at 70 and can affect only positions 70
through 76. The fields are disjoint.

For an infinite command stream `w`, concatenate its words. In the first
digit only, replace 3 by `2+x`. Call this suffix `marked(x,w)`.
A prefix of length `n>0` is active if the digit at `n-1` is 0 after
one scan and has high bit 1 after two. Both tests use only the prefix.
The word `23` is active. Any finite prefix can be made active by
appending two digits, given explicitly by `cap`.

If an active prefix precedes `marked(x,w)`, 84 scans give an active
prefix of length `n+228` followed by `marked(y,tail(w))`. Here `y`
is bit `x` of the first command. The entire prefix stays in the
computation. The only change in the unread suffix is the new marker.
The step closes for **all** active prefixes, initial registers and
infinite command streams. See `Frame.next`, `Frame.forever`, `factor`
and `unchanged`. Any binary truth table and external bit can be
compiled into a command by taking that column of the table. Theorem
`program` gives the resulting sequence of gate evaluations.

Starting from `23`, at stage `k` the cut is `n=2+228k`. At each
positive stage the four preceding digits are `2013` for register 0
and `3330` for register 1. All command words end in `2330`. If the
remaining command stream is cyclic, the last mismatch with its
periodic continuation is therefore `n` for 0 and `n-4` for 1. This
also works once an arbitrary initial program has reached its cyclic part.

## Finite words and independent target bits

For each step, append just the current marked command word to the
consumed prefix and apply the ordinary finite-word scan 84 times.
The result is precisely the new prefix. Theorems `finite` and `family`
prove this recurrence. Undoing 84 scans and peeling off 228 digits
retrieves the preceding prefix, old register and both alternatives
of the consumed command. Theorem `record` iterates this decoder.

A second statement holds with just one correctly encoded command and
an **arbitrary** next digit and continuation. If the next digit has
low bit `d`, its low bit after the 84 scans is `d xor (1-y)`. Choosing
the NAND column for a separate input `b` makes this `d xor (x and b)`.
The three bits can be selected independently. The active prefix test
still recurs. With arbitrary target data the new suffix need not be
a marked program. The indefinite closure above uses the encoded suffix.
See `Window.advance`, `Window.toffoli` and `independent`.

## Physical coordinates and a one-site check

At scan `s`, digit `i` is the pair of sites `s-i-1` and `s-i`
at tick `s+i`. The canonical seed has blank sites from 0 to the right.
Its first two ticks prepare the 456-cell reader of `Rule30.Forward`.
The marker is then one literal cell at site `-2-144k` and tick
`2+312k`. At each such event the next three cells are `001`, exactly
the two active-prefix tests in diagonal coordinates. Conversely,
`realize_all` and `read_injective` reconstruct the entire left half-row
from the diagonal. This gives the step for arbitrary active prefixes.

A finite program followed by command 1 forever uses one fixed
456-periodic left background and the blank right background. Only a
finite interval depends on the program and register. Theorems
`exterior` and `fixed` give explicit bounds.

In a separate trial, replace just the register site at any checkpoint.
All earlier diagonals are identical. The current diagonal changes only
in the marker's low bit. Every later checkpoint obeys the same law
from the replacement. On command 1 forever, flipping the site changes
every subsequent boundary by four digits. See `persistent`. The
ordinary recurrence uses no intervention.

The control here has two states. The archived prefix can be decoded,
but these results do not feed its old records back as new commands.
An ultimately periodic command sequence gives ultimately periodic
register dynamics. A universal tag-system simulation remains open.
