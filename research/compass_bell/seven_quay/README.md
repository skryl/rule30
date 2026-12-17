# Generated visits at the stationary detector

Fix an arbitrary natural number `m` and bit `b`. Use the
[Harbor](../seven_harbor/README.md) preparation with delay
`15*m + 6` and command `b`. The only detector is the six letters
`001011` at sites −2 through 3, enabled at **every tick**.

One fixed 260,000-phase binary cyclic tag system (CTS) now scans
the entire eastern word of this very preparation. It starts with
the finite checkerboard and the initial clock corrections. It
runs through the delay as well as the recurring part. The first
`m+1` visits generate phase-zero one heads. **Every such head
comes from an appendant.** All those visits are silent. At the
next visit the head has phase `b`. Later heads alternate between
the two phases. The first positive report may therefore follow
arbitrarily many suppressed requests. Both machines can continue
forever without interventions.

## Exact correspondence

The namespace is `Rule30.Watched.Control.Seven.Edge.Quay`. Let

* `s = Harbor.code.row (input m b)` be the initial physical row,
* `y(i)` be the ordinary binary run starting at `source m b`,
* `d(n) = 15*n + 13`, and
* `M(i)` mean that `y(i)` has a one head at binary phase 1.

The theorem `station` gives strictly increasing indices `j(n)`.
At each such index the head is one. Its phase, zero or one, equals
the actual value of site 3 at physical time `d(n)`. The appendant
writes that digit back into the next data frame. The whole initial
tape has already been consumed. The next selected index exceeds
`j(n) + 2^(15*(n+1))`.

For **all** binary times and physical ticks the theorem proves

```
M(i)          ↔  ∃ n, i = j(n) and detector fires at d(n)
fires at u    ↔  ∃ n, u = d(n) and M(j(n)).
```

It also supplies frame times `t(n) ≤ j(n) < t(n+1)`. At each
`t(n)`, `Linked` identifies the live data word of the actual
binary tape with **every** positive-indexed site of the physical
row at time `15*n`. The exact scanner transition in `epoch`
and `Linked.one` computes one Rule 30 update. This profile
recomputes Harbor directly. The Spring moving row and the Well
control recurrence are unnecessary for this comparison.

`first` gives the first mark at index `j(l)` and first physical
report at tick `d(l)`, with `l=m+1` if `b=1` and `l=m+2` otherwise.
Every preceding visit is a generated one head at phase 0.
`turns` gives the subsequent alternation. `isolated` and
`aperiodic` show that the binary mark times are not ultimately
periodic. The physical reports recur every 30 ticks after the
first.

**Scope.** This is a particular family of initial tapes for one
CTS built to compute these Rule 30 updates. Both inputs always
eventually report. The theorem does not give a simulator for
arbitrary target systems or a general halting reduction. The
finite launch region grows with the requested delay. It does
not grow with the number of later visits to be observed.

## Clock and data tracks

The common [Well](../seven_well/README.md) kernels handle the
binary one-hot encoding, prefix sums, clock growth, and special
ticket tokens. A `Well.Profile` supplies the final local rule and
the next frame phase. Well's original profile is `moving`.
Quay cycles through time labels 15 to 29. It uses the shared
phase-27 update to generate a ticket for physical phase 13.

Adjacent tagged digits in the initial frame carry the finite
corrections to the period-15 clock. Each stores the exclusive
or of the desired pulse and the periodic value, latest pulse
first. The last tag holds site 0. Each epoch shifts the flags
toward that tag, inserting zero at the far end. Only the next
clock digit uses the consumed correction. After exhaustion the
clock continues by itself. The scanner has no precomputed list
of measured bits. It recomputes each from its neighbors in the
eastern word. Site 3 has an isolated tag. Its ticket's appendant
becomes the actual digit in the next frame.

## Single-cell diagnostics

For any diagnostic mask that leaves the `m+1` dormant visits
alone, `flight` and `Flight.sync` match a redirected ticket
appendant with one flip of physical site 3 just after that
visit's reading. The full eastern words still agree at frame
times. `opposite` makes only one change on each side. Every
later probe value is complemented and every later marked and
unmarked choice reverses, with the copies evolving ordinarily
after that one change. Diagnostic edits are absent from
`station` and `first`.

## Executable checks

```sh
python3 -m research compass_bell_aperture_seven_quay 000 --m 0 --bit 1 --timed
python3 -m research compass_bell_aperture_seven_quay 010 --m 8 --bit 0
```

The edit string begins **after** the dormant visits. In the first
command the first two binary ticket indices are
286,159,093,760,540,000 and 306,957,076,248,038,561,367,100,001.
Their phases are 0 and 1, corresponding to physical ticks 13 and
28. The exact integers use the accelerated counts from Well. The
tests compare compressed counts against literal token passes
with binary zero runs skipped, check the complete eastern word
against the physical cone every tick, and compare all tickets
with continuous detector replay.
