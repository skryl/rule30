# A fixed cyclic tag program for the seven-tick receiver

The cyclic tag program has **3,384 appendants**. It reports when it
reads a one at phase 4, counting from zero. For every finite bit list b,
start the program at phase zero with the binary tape `Scan.tape b`.
Start Rule 30 with the literal patch from
[the seven-tick receiver](../seven/README.md), using the same b.

* The cyclic tag program reaches its marked one if and only if 01
  occurs at sites 0 and 1. The Rule 30 test stays armed on every tick.
* At each request up through the first success, the program's data
  gives the entire positive half of the physical row. The program
  makes the same decision from that data. A declined request renews
  the correspondence. A success gives the first physical alarm 21
  ticks later.
* If there is no alarm, the cyclic tag program keeps running on a
  nonempty tape forever.

No instruction count is supplied. The program generates new data and
an enlarged clock on its own tape. The corresponding Rule 30 row uses
no blocks of stock per return. The program was built to implement this
particular growing-word recurrence. The result concerns a fixed program
on the stated input family. It neither handles arbitrary cyclic tag
programs nor establishes undecidability or universality. In particular,
the conditional infinite-run theorem does not exhibit an input on which
the detector stays silent forever.

## Binary program

There are 423 token types. Number them from 0 through 422, in the order
given by `alphabet()` in `compass_bell_aperture_seven_source.py`.
Token j consists of a single one at offset j among
`423 * (8 + delta(j))` bits, with the rest zero. At a token boundary
the phase has the form 423p. The only appendant selected while reading
the token is at 423p+j, and the next phase is 423 times
`(p + delta(j)) mod 8`. This lets the binary program carry an
eight-valued state from token to token. An exit appends eight consecutive
flags. Each flag has index 4 and advances p by one. The program therefore
encounters a marked one from every incoming state during that group.

Two unmarked appendants differ in both length and population modulo
3,384. Phase 1692 writes 5,499 bits with one one. Phase 1698 writes
6,768 bits with two ones. Thus the table falls outside both the
[aligned](../crest_aligned/README.md) and the
[uniform-residue](../crest_uniform/README.md) families.
`Scan.varying` checks the two residue inequalities.

## Data, clock and scans

Initially let m be the bit count of b plus 16, k the binary length
of m, and N the power of two `2 * 2^k`. A frame has N clock tokens,
a separator, m data tokens and an end token. Each data digit is a
residue modulo four. The low bit holds the ordinary physical data.
The high bit marks positions 0, 12 and 13 initially, counting from
positive site 1. All markers move one place to the right per update.
At data age r, position r+i stores the value at site 1+i. The data
length increases by two per update to accommodate the growing word.
The time modulo seven travels in the data and end tokens.

Each data update takes N−1 rounds of three tape scans each. The
following identities explain how a cyclic tag program can recover
three neighboring digits on the last round using just its phase and
the token under the head.

Let S shift a digit sequence right by one, bringing in zero. Write
D for I−S and P for prefix summation, the inverse of D. Modulo four,

    D^N = I + 2 S^(N/2) + S^N.

On the data indices below N/2 this is the identity. On even clock
digits it is the identity all the way up to N−1. The initial clock
is the alternating sequence 2, 0, 2, 0, … obtained by applying P twice
to a leading 2 followed by zeros. Its last digit after r applications
of P, for 1 ≤ r ≤ N−1, equals 2 exactly at r = N−1.

1. The first scan takes one prefix sum of the clock. At the separator
   it records whether the last clock digit was 2. It copies the data.
2. The second scan uses this signal to keep the clock or write a new
   alternating clock twice as long. On the data side, the low bit of
   p retains the signal, and the other two bits take a prefix sum.
   For one data index, let x be the digit at the start of the update,
   y the latest sum and z the new sum. On the last round,
   `y = D²x` and `z = Dx`. The three neighbors are then
   `x - 2z + y`, `x - z` and `x`, with arithmetic modulo four.
   The middle digit's marker and the Rule 30 output give the new
   digit. An isolated marker selects the wall bit on the left.
   At time zero modulo seven, the adjacent markers test whether
   either marked bit requests an exit and the preceding bit allows
   it. Success emits the flags.
3. The third scan restores the token types and the starting phase.
   Any emitted flags reach the marked one during this scan.

## Replay

```sh
python3 -m research compass_bell_aperture_seven_source 2
python3 -m research compass_bell_aperture_seven_source 31 --ticks 2
OPENBLAS_NUM_THREADS=1 python3 -m research compass_bell_aperture_seven_source 31 --ticks 8 --compressed
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven*.py'
```

Payload 2 requests immediately. The first marked one follows 56,698,924
binary pops. Payload 31 begins with a vetoed request. At tick 7 its
regenerated data succeeds, so the first physical report is at tick 28.
The cyclic tag program takes 48,936 scans including the last partial
scan and consumes 918,747,110,236 bits before reaching the marked one.
The compressed replay uses NumPy to count the zero runs between
successive ones. It visits all clock rounds and applies the same
appendants at the same phases. Both replays compare returned data with
sampled Rule 30 rows. The clock doubles **per data update**. The bit
counts explain why long examples are best handled by the proof.

## Lean

Import `Rule30.CompassBellApertureSevenSync`. In namespace
`Rule30.Watched.Control.Seven.Scan`, `alarm_iff` is the marked-one
equivalence, `synchronized` proves agreement at every request and
`running` gives nonexhaustion on silent inputs. `marked_example`
certifies the 19-bit payload 518777 with 527 prior rounds, 298 vetoes
and first alarm at tick 3710, including eventual reachability of the
marked cyclic tag bit. The proof relates complete groups of scans to
physical updates. It makes no constant slowdown claim.
