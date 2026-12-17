# Canal Stem

A fixed stationary detector can miss arbitrarily late generated
marks on genuine moving Queue clocks. This result applies to the
period-two installation below. It allows an arbitrarily large
finite detector at any fixed site, reading every ordinary tick.
It places no bound on the detector's response time.

## A pair with one different raw bit

Choose integers `p,m ≥ 0` and bits `a,u`. Use input `a01` and the
cyclic program

```text
(ε, 1(01)^p, 010u 0^(4m+1), ε)
```

Mark phase 3 with occupied head 1. The two programs share the
shape `[0, 2p+1, 4m+5, 0]`. The moving reader receives this shape
and reads the raw bits from the row.

| Bit u | After 3 commands | After 4m+7 commands | Outcome |
|---|---|---|---|
| 0 | 0100 followed by 4m+1 zeros | 0 | Empty after 4m+8 commands |
| 1 | 0101 followed by 4m+1 zeros | 0 followed by the same appendant | First mark after 4m+11 commands |

Both branches first skip the second appendant and consume the
third. On the positive, the first four generated symbols write
a fresh copy of the third appendant. The following `4m` zeros
take `m` full laps. Reading the next four letters `0010` appends
the second appendant. The new head is the fourth letter of the
fresh copy. The proof includes the full moving Queue path and
a marked parse. Flipping that actual tap at launch excludes a
marked parse on the edited row.

Use the same `n`, western preparation, `q` and three literal input
pins as [Sprout](../sprout/README.md). Replace the entire
word starting at `d = q+44`. The following integers are packed
with the lowest site first.

```python
k = p + u
read = 1 | sum(1 << (2*i+1) for i in range(k+2))
initial = read ^ ((read >> 1) | (read >> 2))
```

The finite patch begins at `41n+1` and has `1073684+2k` sites.
The upper tail is zero. At tick zero three adjacent cells differ
between the two programs, starting at `q+2p+47`. At tick one a
single cell differs, exactly the changed raw bit at `q+2p+50`.
The whole header alternates with period two in the moving frame.
Every tap address and every value at those tap addresses agree
at equal times. Which commands the raw reader takes depends
on the changed table.

At every ordinary tick `t`, all sites strictly below `q+2p+47+t`
agree. Taking `p=m` large enough puts any fixed detector entirely
inside the identical region for all time. Either it misses the
positive, or it fires on the negative. The specific western
Sprout detector stays silent on both branches.

The table size grows in this argument. It leaves open a modified
installation, a different clock, or another mechanism that routes
the table information west.

## Positive control

Keep the six Sprout inputs and use

```text
(ε, 1, (0101)^(m+2), ε)
```

The upper header has `k = 2m+3`. Its actual occupied length grows
with `m`. The Sprout detector retains both generated positive
report times and all four permanent silences. The two growing
negative inputs consume the extended physical appendant. After
`3+4r` commands each has `4(m+2+(m+1)r)` symbols. The launch count
on positives is still fixed.

## Verification

Import `Rule30.WatchHeadCanalStemResult` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem`.
Use `Base.atTick`, `Base.trail`, `Base.contrast`, `missed` and
`noDetector` for the indistinguishable pair. Theorem `occupied`
gives a second late example using a physically extended alternating
third appendant ending with a zero. Theorems `works` and `unbounded`
give the positive control.

The small replay checks the source outcomes, physical upper fields,
single read-time difference and a finite prefix of their evolution.
The infinite-time claims are proved in Lean.

```sh
python -m research watch_head_canal_stem 5
python -m research watch_head_canal_stem 60 --prefix 20
```
