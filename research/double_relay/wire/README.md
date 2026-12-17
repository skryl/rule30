# Writing Y back into the next instruction

A fixed two-counter machine now uses the sign it writes on one
positive X record as the next value of Y. This happens on every
positive record of a single Rule 30 orbit. The number of such writes
is the arbitrary input X. The same fixed column detects halting.

## Program

The positive exit of DEC subtracts one. The zero exit leaves the
register at zero.

| Label | Instruction | Positive or unconditional | Zero |
|---|---|---|---|
| first | DEC Y | second | test |
| second | DEC Y | first | bypass |
| test | DEC X | bump | halt |
| bypass | DEC X | first | spin |
| bump | INC Y | first | |
| spin | DEC Y | spin | spin |
| halt | HALT | | |

For starting values `(a,y)`, the first two labels consume Y. An even
Y selects `test`, an odd Y selects `bypass`. When X is positive,
the two routes return to `first` with the same X minus one and
respectively Y equal to one or zero. Thus each return determines the
next zero branch. Once X reaches zero the program halts exactly when
`(a+y)%2=0`. On a miss it remains in `spin` forever.

[Wire.sim](../../../Rule30/DoubleRelayWireSim.lean) gives a realization of
ordinary instructions with both natural numbers independent at entry.
Each active step uses 13 ticks. The last miss consumes the terminal
tail and padding before entering the silent loop. The constructed
program has a simple parity predicate. Y ranges over only zero and
one after its initial drain. General two-counter compilation and
unbounded regrowth of both registers remain open.

## Physical bank

Write `n = 2*floor(y/2)+1`. Choose any capacity `m >= n+3*a+3` and
fill `p = m-(n+3*a+3)` neutral digits. Starting from the rightmost
head, the opening digits are

```
2 repeated n times
(0 0 2) repeated a times
0 2 2
0 repeated p times
```

Each digit uses the existing [signed two-bit device](../../../Rule30/DoubleRelayGuardDigit.lean).
On input bit q, the physical closing pair represents `(digit-q)%4`.
Its high bit is the next command. Zero copies the bit and two inverts
it. Every positive X record has the same three opening digits,
independent of the eventual branch choices. The only additional input
is `y%2` in the head cell. In particular `paired` proves that inputs
`(a,2k)` and `(a,2k+1)` at the same capacity differ at exactly that cell.

Let `T=13*m`, `N=Window.index T`, `K=29+13*N` and `C=K+9*m`.
The active head after r digits is at `C-9*r`. The isolated rightmost
one starts at `C+1` and moves right at unit speed. Given a bound
on the right support, [Wire.read](../../../Rule30/DoubleRelayWireRead.lean)
recovers the head from this one, then reads staggered digit openings
from the current row. The leading twos and total number of twos recover
the counts. Distinct opening triples separate the two phases of each
positive X record. `Live.unique` rules out two source configurations
for a single live row at fixed capacity.

The zero tests need only local samples. At head s let H denote the
bit at `s-18` and L the bit at `s-27` thirteen ticks later.
[At.zeroY](../../../Rule30/DoubleRelayWireTaps.lean) uses
`!H || (!q && !L)` on the Y steps. `At.firstX` uses L for the
`test` instruction. `At.markX` uses H for `bypass`.

## Every write can be reversed

For any `0 <= i < a`, put `r=n+3*i+1`, `u=13*r+11` and
`j=C-9*r-7`. [At.feedback](../../../Rule30/DoubleRelayWireLoop.lean) proves
the following for the bit b at tick u and site j.

* At tick `u+2`, site `j-2` has b and the complete state decodes to
  `first, X=a-i-1, Y=b`.
* The local Y zero test returns the complement of b.

[At.reroute](../../../Rule30/DoubleRelayWireReroute.lean) reverses just the
written bit at `(u,j)`. Both successor rows have the same remaining
digit bank and right clock. `Fork.read` gives the opposite Y at
unchanged X. `Fork.later` switches every later X dispatch through
the terminal record. The fixed-column verdict also reverses, with
all earlier samples retained, including the pair across the edit.

## Fixed receiver and size

The final sign reaches the [compact Flare key](../watch_column/README.md)
at tick T and site K. The two zeros at site 2 and the simultaneous
three zeros on sites 1 through 3 first occur at
`D=T+53+26*N` on acceptance. Both are absent forever on a miss.
[At.missing and At.forcedMissing](../../../Rule30/DoubleRelayWireBeat.lean)
also characterize the first missed high of the 11-tick rhythm at
site 2, one tick after the start of the accepting pair.

[Wire.encoder](../../../Rule30/DoubleRelayWireInput.lean) counts true symbols
as X and false symbols as Y, choosing the smallest fitting capacity.
Its patch runs from site 9 through `C+1`, with a fixed period-143
left exterior and blank right exterior. `cost` gives
`3*length <= 365*m+456`, `3*D <= 715*m+939` and
`m <= 3*inputLength+4`. `install` and `pair` link this encoder,
the operational simulation and the stationary detector.

## Replay

```sh
lake build Rule30.DoubleRelayWireInput Rule30.DoubleRelayWireBeat
python3 -m unittest discover -s tests -p test_double_relay_wire.py -v
python3 -m research double_relay_wire 4 4
python3 -m research double_relay_wire 4 4 --edit 1
```

The first replay writes `1 0 1 0` and reports the first pair at
4889. Editing the second write at tick 128, site 2409 changes the
received digits to `1 1 0 1` and the program enters `spin`. The
Python replay checks finite samples, including multiple edits.
The Lean all-time single-edit theorem covers any one positive record.
