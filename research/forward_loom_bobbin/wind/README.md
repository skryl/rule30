# Wind gives a size limit for reusable Bobbin symbols

Suppose one symbol in a proposed controller is a word of high
residues. Suppose it can receive either of the two consecutive
write-phase pairs `43` and `34`, and after either choice its
descendants again form an admissible word. **No finite bound on the
admissible lengths is possible if any word contains a residue other
than 3.** The words can change both their representation and their
meaning as the controller runs.

[Wind.obstruction](../../../Rule30/ForwardLoomBobbinWind.lean) formalizes
these exact hypotheses. The result allows unbounded representations,
and does not apply if only a restricted order of phase pairs is
reachable or if the surrounding tape helps rebuild the symbol. It
does not settle five-phase universality.

## One choice forces growth

Pass the first productive digit r after d leading threes. Its first
write position is p + d modulo five. Only twenty combinations of d
modulo five and r are possible. For at least one of the two phase
orders its descendants start with a residue from 0, 1, 4.
[Wind.cases20](../../../Rule30/ForwardLoomBobbinWind.lean) checks all of them.
For instance the one-digit word 0 produces 01 at phases 43 and
nothing at 34. The word 33330 does the reverse with a surviving 0.

From that point use only `4343`. The
[Spool substitutions](../spool/README.md) preserve this
alphabet and give every digit at least two children. Thus one
descendant alone accounts for at least 2^n digits after n further
rounds. The suffix of the original word is immaterial. The initial
choice does not depend on n.

## Both phase orders on a single finite input

[Wind.both and Wind.actual](../../../Rule30/ForwardLoomBobbinWindRun.lean)
place both trials on one unmodified Bobbin source tape. The chosen
round count n fixes a controller and a repetition count, independent
of the data. In the residue FIFO take

```text
m = 2 + 4 n
s = 43 followed by n copies of 4343
stock = 5^m copies of the supplied word
code(4, s, empty)   stock   33330   stock   00003
```

Use the fixed X/Y packing from Spool. Each whole stock returns all
m phase positions unchanged by the finite action order theorem.
The middle adapter exchanges the first two positions and dissolves.
The last adapter undoes the exchange. The output therefore contains
the descendants of the first copy in each stock under the two
promised orders. At least one of these two single copies provides
the growing lineage. This is a finite realization of each size
test, with exponential repetition of the data. The abstract
obstruction itself is independent of any selected round limit.

[The replay](forward_loom_bobbin_wind.py) executes the exact
one-position FIFO with shared subwords. The tests include a direct
binary check of the installation and output. This is a statement
about the source and its phase interface. It gives no Rule 30 alarm.

```sh
python3 -m research forward_loom_bobbin_wind 0
python3 -m research forward_loom_bobbin_wind 33330
python3 -m unittest test_forward_loom_bobbin_wind
```
