# A one-bit loop that reads its own writes indefinitely

[Replay the loop](https://rule30.computer/#circuits?demo=loop) · [Flip the first write](https://rule30.computer/#circuits?demo=loop&flip=0&t=8)

Place the five cells `01RCD` at sites −2 through 2. Repeat `11100` to
their left in increasing site order. Any right continuation works.

```text
... 11100 11100 01 0 0 1 000000 ...
                   R C D
```

The bit at site 0 is R. At tick 3 site −1 contains `NAND(R, C OR D)`.
At tick 6 site −2 holds the result of a **conditional load**. If C is
one, keep R. If C is zero, take D. This result is readable forever on
the original Rule 30 orbit.

| Tick | Physical site | Sample in this example |
| ---: | ---: | --- |
| 0 | 0 | R = 0 |
| 3 | −1 | NAND(0, 0 OR 1) = 1 |
| 6 | −2 | C = 0 selects D = 1 |
| 7 | −1 | Write 0 |
| 8 | −2 | Read back 1 |
| 9 | −3 | Store 0 |
| 10 | −2 | Write 1 |
| 11 | −3 | Read back 0 |
| 12 | −4 | Store 1 |

## Why it keeps working

Each round starts at some site $j$ with `...11100 01 b 1` through $j+1$.
The marker `01` precedes the bit $b$ and a 1 follows it. Three ticks of
`left XOR (center OR right)` give these samples.

| Elapsed ticks | Site | Value |
| ---: | ---: | --- |
| 0 | $j$ | $b$ |
| 1 | $j+1$ | $\neg b$ |
| 2 | $j$ | $b$ |
| 3 | $j-1$ | $\neg b$ |

The first update sends the inverted bit **right**, the next brings its
inverse **back to the original site**, and the third moves one site left.
The marker, the entire left tail and the trailing 1 all return in this shifted
frame. The next round has exactly the same starting conditions even if
the wake on the right has changed.

At tick $6+6k$ the raw cell at $-2-2k$ equals the selected bit for every
natural number $k$. At tick $9+6k$ the cell at $-3-2k$ holds its inverse.
Extending a replay uses the same initial patch at every horizon.

## Did the written bit affect what came back?

Run a separate diagnostic copy. Set only the newly written cell at $j+1$
to $v$ just after the first tick of a round. The whole row then equals
what Rule 30 would have produced from an otherwise identical starting row
with stored bit $\neg v$. One tick later the original site reads $\neg v$.
The next round starts in a valid state storing $v$.

Even arbitrarily late samples remember that change. Measured from the
intervention, site $j-1-2k$ holds $v$ after $2+6k$ ticks. A separate
test that changes only the reread site also changes the next store.
The ordinary trajectory has **no interventions**.

## Proof and reproduction

[Loop.lean](../../../Rule30/Loop.lean) proves the tail and marker regenerate
(`Prefix.next`), the first computation (`Prefix.nand`), the conditional
load (`load`), the recurring physical samples (`cycle`, `round` and
`retained`), and the response to interventions (`Ready.change_write`,
`Ready.response`, `Ready.change_read` and `Ready.retain_write`). The
`selector` theorem instantiates a five-cell patch on a blank right tail.

```sh
python3 -m research loop 001 --rounds 8
python3 -m research loop 001 --rounds 8 --flip 0
python3 -m research loop 011 --right 1011 --rounds 12
python3 -m research loop --discover
make check
```

The small discovery check searches left periods of length 1–5 and all
two-cell markers in this layout. The Lean proof does not assume its results.

## What this adds

The [NAND queues](../feedback/README.md) test several bits for three rotations.
This separate loop carries **one bit for unbounded time**. It loads once,
then inverts its value deterministically. A universal implementation would
still need data-dependent processing on growing writable storage and a
fixed window that recognizes a marked event.

A [second theorem](../../../Rule30/Edges.lean) explains one restriction on readers.
Start with a finite patch between periodic tails. At tick $t$ a reader
may see all sites $i\le a-t$ and $i\ge b+t$ and update a memory of $m$
states. Each side consists of a finite initial segment and a periodic
continuation. Let $N$ be the sum of the two initial segment lengths and
the two period lengths as computed by `Edges.span`. The combined view
and memory repeat by tick $m2^N$. An alarm on this information occurs
before that bound if it ever occurs. This excludes an undecidable
halting test by such a computable reader. The one-bit loop moves
more slowly and lies between those two edges.
