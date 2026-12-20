# A generated result becomes the next gate’s input

On the same [field board](quotient_field.md), a second sequence of
clocks exposes an infinite chain of adjacent gates. Each gate writes
one physical bit. This bit becomes the following gate’s low input. No
observer writes it back. The two-division controller supplies the
decision bit D once, and the same D controls every gate.

~~~text
                  decision D
                      │
low input A ───────── AND
                      │
high input B ──────── XOR ── result H ───────────── next low input
~~~

[Chain.linked](../../../Rule30/TrackSpoolQuotientFieldChainUse.lean)
proves the chain and a causal diagnostic for every step. Flip just H.
The following low input changes. The following high input stays fixed.
The following result changes **if and only if D is one**. Each
diagnostic changes a separate copy of the orbit.

## A concrete trace

For a population congruent to two modulo four, the first division
succeeds and the second fails. The computed decision D is one.
The [replay](quotient_chain.py) gives these first eight gates.

| Gate | Low A | High B | Result H | Local input clock | Local output clock |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 12 | 20 |
| 1 | 0 | 0 | 0 | 17 | 22 |
| 2 | 0 | 0 | 0 | 11 | 28 |
| 3 | 0 | 1 | 1 | 11 | 36 |
| 4 | 1 | 0 | 1 | 36 | 38 |
| 5 | 1 | 1 | 0 | 30 | 36 |
| 6 | 0 | 0 | 0 | 21 | 31 |
| 7 | 0 | 1 | 1 | 31 | 38 |

The last two columns are phases. Absolute times always increase.
For a program with N Octave operations, put `L = 4776N + 1194` and
`T = 3552N + 897`. Add the following offset to both local clocks of
gate d.

~~~text
T + 1776 floor(d / 2388) + 2^(305 + L + d + 3)
~~~

At absolute tick t the low site is `t − L − 1 − d` and the high
site is one farther west. Thus the high output of gate d and the
low input of gate d+1 lie on the very same ray. The
[clock proof](../../../Rule30/TrackSpoolQuotientFieldChainPositions.lean)
uses only width and address. Selecting these cells still requires
an observer. The board has no stationary detector for this sequence.

## Why the handoff is causal

In the frame moving east one site per tick, let x and y be the two
target bits, with x to the east. Let r and s be the next two bits
east of x. Rule 30 takes this pair to

~~~text
x' = x XOR (r OR s)
y' = y XOR (x OR r)
~~~

Over any finite interval with fixed eastern inputs the action is
`x' = x XOR a`, `y' = y XOR b XOR (c AND x)`. The
[window verifier](../../../Rule30/TrackSpoolQuotientFieldWindow.lean)
checks all 2,388 addresses in parallel. The two possible pulse
histories share the same windows. At a gate, `b = 0` and `c = D`.
Those equalities hold for both raw bits set arbitrarily.

The gap to the following gate acts on the next pair. It has
`a = c = 0`. It therefore passes the result unchanged and can only
flip the other input by a fixed amount independent of the pair.
A [full-period return](../../../Rule30/TrackSpoolQuotientFieldChainBridge.lean)
lets this argument work when the following local clock is earlier.
The [kernel certificate](../../../Rule30/TrackSpoolQuotientFieldChainCheck.lean)
checks the wrap between consecutive blocks as well.

## Other operations on these cells

[Two other clock choices](../../../Rule30/TrackSpoolQuotientFieldWindowRaw.lean)
give an exact two-bit decrement modulo four when D is zero, or a
Toffoli gate when D is one. Each alternative holds both bits on its
inactive branch. The respective intervals can overlap. They describe
different observations of the same row, with no physical selector
switching between them. At the separate changing addresses from the
[field construction](quotient_field.md) the low input alternates on
successive visits. So the active instruction alternates between
writing the high bit and leaving it alone.
[Order.consumes](../../../Rule30/TrackSpoolQuotientFieldWindowReuse.lean)
checks that a one-cell change to the high result reaches the next
execution under the same instruction.

## Limit

The [period proof](../../../Rule30/TrackSpoolQuotientFieldChainPeriod.lean)
shows that the unedited chain’s low inputs, high inputs and results
repeat after 2,388 gates. The increasing delays restore the same
pulse profiles. The per-hop intervention proves direct causal use at
every hop. It gives no claim that a single edit retains the complete
gate semantics indefinitely. Replacing the periodic operand stream
with evolving computational data and using the result to select a new
controller decision remain open.

## Reproduce

~~~sh
lake build Rule30.TrackSpoolQuotientFieldChainPeriod Rule30.TrackSpoolQuotientFieldWindowReuse
python -m unittest tests.python.track.test_track_spool_quotient_chain
python -c 'from research.track.spool.quotient_chain import stream; print(stream(True)[:8])'
~~~

The vectorized search propagates the paired maps for a whole block,
then closes a cycle of compatible gate windows. The tests check every
two-bit input at every window for both pulse histories, all transfers
around the block, and reproduction of the Lean certificates. The
dyadic delays are handled by the proof.
