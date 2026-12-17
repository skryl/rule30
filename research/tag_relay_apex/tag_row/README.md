# A fifteen-site stop signal for ε, ε, 011

Look for `111101100110001` at sites −894 through −880, read west to
east in a single Rule 30 row. Check on every tick starting at zero.
The same word works for all sixteen starting tapes of the
[stationary register](../tag/README.md). The test uses no clock,
history, phase label or second detector.

[RowWord.alarm](../../../Rule30/TagRelayApexTagRowWord.lean) proves the exact
times. Write \(w_n\) for the tape after \(n\) cyclic tag steps, keeping
the empty tape empty. The detector fires at tick \(t\) exactly when

\[
  t=17{,}380n+2{,}107\quad\text{and}\quad w_n=\varepsilon
\]

for some \(n\ge 0\). [RowWord.first](../../../Rule30/TagRelayApexTagRowWord.lean)
gives the corresponding first match. For example, `01 → 1 → ε` gives a
first match at 36,867 and another at 54,247. The orbit starting with
`011` repeats `011 → 11 → 1 → 011` and never fires.

## From a row to a column

* [RowWord.forces](../../../Rule30/TagRelayApexTagLiteral.lean) checks all 64
  completions of the 21-site light cone. Every row with the detector
  word has `10011100101` at site −884 over the next eleven samples,
  counting the current row. The packed words are `0x466f` and `0x539`,
  respectively, with the first bit least significant.
* [Short.alarm](../../../Rule30/TagRelayApexTagShort.lean) excludes every spurious
  occurrence of that column word, including matches across visits.
* [RowWord.launch](../../../Rule30/TagRelayApexTagLiteral.lean) proves the
  converse on each empty visit. At tick 662 of the visit, a prefix
  of 3,464 sites extending from −3,064 through +399 is known. A checked
  evolution retains the required sites across 1,445 further ticks, even
  with free material to the east. At 2,107 the exact row word is present.

[RowWord.minimal](../../../Rule30/TagRelayApexTagRowSize.lean) gives a limited
minimality result. On a row with this marker, **any contiguous strip on
that row that forces this column word for every exterior** must include
−894 and −880. Flipping only −894 changes the last column sample by
left permutivity. Keeping every site west of −880, then installing the
continuation giving `0x866f` on the first 19 cone sites, changes sample
eight. The fifteen-site bound does not exclude shorter detectors that
use additional properties of the installed orbits or a different date.

## Simulation and scope

[Clocked.simulation](../../../Rule30/TagRelayApexSimulation.lean) turns this
kind of all-time detector law into the repository's `Simulation`
relation. It pairs each reachable source configuration with the actual
row at the start of its visit. A live step advances the orbit a positive
number of ticks with no intervening alarm. A halted configuration is
followed by a match at the prescribed offset.
[RowWord.physical](../../../Rule30/TagRelayApexTagRowWord.lean) supplies one
encoding with common periodic exteriors and proves source halting iff
the literal detector ever matches. This instance covers sixteen tapes
of length at most seven and one fixed program. It does not establish
unbounded storage or universality.

## Raw replay

```sh
python3 -m research tag_relay_apex_tag_row 01 --visits 4
python3 -m unittest discover -s tests -p test_tag_relay_apex_tag_row.py
```

The [replay](tag_relay_apex_tag_row.py) samples all fifteen sites at
every tick before comparing with a reference cyclic tag run. One extra
command covers the western light cone of the final samples. With the
native helpers built, the [tests](../../../tests/python/tag_relay_apex/test_tag_relay_apex_tag_row.py)
check 104,280 consecutive rows for each of the sixteen starting tapes.
