# An alarm with no clock or stored samples

Read four absolute sites of the current row at every ordinary tick.
Call the bits A, B, C and D in this order.

| A | B | C | D |
| ---: | ---: | ---: | ---: |
| −11 | −8 | −7 | −1 |

Report if **AB = 00**, **AC = 00**, **BD = 00** or **ABD = 111**.

A positive has infinitely many reports. A negative has none.
Listening can start at any tick, even long after the first
report. The first report has all four bits high. Later reports
can use any of the clauses. The test uses no earlier sample,
phase, queue index or counter.

This holds on all armed Flare receivers. On [Spark](FORWARD_LOOM_SPARK.md)
and [Spool](FORWARD_LOOM_SPOOL.md) it detects genuine tape exhaustion
under their respective promises. In Spool, changing only the actual
empty cell at the contact tick restores permanent silence, including
the ordinary history through all earlier ticks.

| First event | Tick relative to the missing high at site 2 |
| --- | ---: |
| Missing high | 0 |
| Spatial 0011 on −2 through 1 | 1 |
| Four-site alarm with ABCD = 1111 | 5 |

Import `Rule30.ForwardLoomQuartetResult` and use namespace
`Rule30.ForwardLoom.Quartet`. See `alarm`, `first`, `timing`,
`restart`, `spark`, `spool`, `date` and `veto`.

## Why another report is inevitable

Consider the eleven consecutive sites from −11 through −1, with
the first site as the least significant bit. Of their 2,048 words,
768 keep the four-site alarm quiet. Draw a directed edge from each
quiet word to each one-tick successor that is also quiet. Check all
four possibilities for the two immediately neighboring cells outside
the strip at every step.

Remove words with no remaining successor, then those with no
remaining predecessor. After 23 rounds there are just twelve words,
a fixed point and one eleven-cycle.

    1365 → 1365

    921 → 239 → 1313 → 1523 → 1052 → 1575
        → 889 → 271 → 1937 → 250 → 267 → 921

The six-bit certificate labels each word by the half-round of
removal, zero for an immediate alarm or 47 for a survivor.
The kernel checks all allowed transitions against these labels
using `checked`. The labels strictly decrease toward a proven
obstruction. By `depth`, silence for 47 ticks on each side
forces a survivor. By `forced`, silence forever would bring both
sites −11 and −10 to period eleven. This contradicts the
[permanent pair disruption](FORWARD_LOOM_ECHO.md).

For a quantitative bound let L be the start of the first double
zero at site 2, one tick before the missing high. For every s ≥ L
there is a report at some tick u ≥ s satisfying

    2(u−s) ≤ s−L+321.

See `lag`. The bound uses the travelling front only in the proof.
The alarm has no deadline and reads no moving sites. The repeated
test is a disjunction of fixed simultaneous patterns. There is
no claim that any particular clause recurs by itself, or that
the installation has eliminated the candidate exhaustion horizon.
