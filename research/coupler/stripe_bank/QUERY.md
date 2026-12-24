# A match keeps a bit and a mismatch clears it

Choose any width n. A [growing register](CLOCK.md) holds n lower
bits. Three adjacent sites above them contain a request A, a high
override H, and a stored bit B. The same preparation works for all
eight settings of these sites. In the ordinary use H is zero.

A cell just below the request supplies a signal P from the lower
register. On the next tick, the former H site goes high exactly
on a mismatch. A match keeps B. A mismatch clears it. At the first
full return **all n lower bits are back and the upper register
displays the result**.

```text
    result = [P = A] AND (H OR B)
```

The override sets the input to one before the comparison. It makes
the result a copy of the match bit. The lower bits do not wait idly
until the read. They keep driving the upper register on every tick.

## What survives

Compare rows differing only at B, with H low. From tick two onward
the upper register readings are always opposite on a match and
always equal on a mismatch. Equality refers to this register. The
two entire rows need not merge.

On a match changing B also causes fresh decisions arbitrarily far
away. In **every band of five consecutive rays** to the east of the
register there is a receiver that infinitely often has the same old
bit in the two runs and distinct bits one tick later. The
[five-ray bound](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow.md)
gives a waiting time of at most 6(d + S + 6) ticks for some such
decision in a band starting d rays above the register, from any time
at or after tick two. Here S = 4 × 2ⁿ.

## What the cells read

Ray j is physical site j−t at tick t. Use the [usual addresses](DEGREE.md)
for the lower bits and let J be the next register. Prepare the clock
through ray J−3, followed by A, H, B, then blanks. The west repeats
every 28 cells. The comparison and all later reads are on this same
orbit.

| Tick | Rays | Readout |
| ---: | --- | --- |
| 0 | J−3 through J | P, A, H, B |
| 1 | J−1 | P XOR (A OR H) |
| S, 3S, 5S, … | J | Complement of result |
| 2S, 4S, 6S, … | J | Result |
| 4S, 6S, 8S, … | J−2 through J+1 | P, 0, result, 1 |
| One tick after any of these last returns | J through J+2 | If H OR B then NOT A else P, 1, complement of result |

Each positive multiple of S also returns every lower bit. From
3S on, the entire clock prefix through the register and its eastern
marker is restored in the standard encoding at these turns.

For n = 1, fixing the lower bit low makes P high. A high request
keeps B. Setting the lower bit high makes P low. The same request
now clears B. In both cases the first direct read is at tick 16.
In the phase-zero example for n = 2, P depends only on the lowest
bit. The theorem works for every width and phase. It does not
assert that every phase uses every lower bit.

## Why the bit is stable after only two ticks

Use a reference clock with the desired result on ray J. The quiet
guard at J−1 forces the two preceding rays to agree. Call their
common instantaneous value p and the reference register value r.
Then the clock updates r to p XOR r.

The actual row agrees through J−3 throughout. Write a,h,b for its
next three sites. After one tick and thereafter either the triples
agree, or h is high and p XOR a equals NOT r. In the latter case
the next actual register value is NOT a, exactly p XOR r. A high p
repairs the entire triple. Such a high must occur in S ticks, since
the reference register complements in that time.

## Verification

* [Local invariant](../../../Rule30/CouplerStripeBankQueryMode.lean) and [two-tick tracking](../../../Rule30/CouplerStripeBankQueryLock.lean)
* [Restoration](../../../Rule30/CouplerStripeBankQueryRestore.lean), [placement](../../../Rule30/CouplerStripeBankQueryPort.lean) and [all turns](../../../Rule30/CouplerStripeBankQueryReturn.lean)
* [Literal inputs](../../../Rule30/CouplerStripeBankQueryLiteral.lean), [retention and readout](../../../Rule30/CouplerStripeBankQuerySelect.lean) and [subsequent writes](../../../Rule30/CouplerStripeBankQueryWrites.lean)

```sh
make orbit_fast
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_query
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_query
lake build Rule30.CouplerStripeBankQueryWrites
```

The finite replay checks 56 rows across three widths through six
turns and a further tick. The infinite statements come from Lean.
This is one request followed by recurring uses of the stored result.
A controller that can issue new independent requests on each turn
remains open.
