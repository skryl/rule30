# Four successive debits and a five-state handoff

A single supplied binary digit undergoes four successive writes on one
right-moving ray. Each write is the Rule 30 left input of the next one.
The next bank receives a live request from the completed arithmetic.
A bank may contain arbitrarily many pairs of bits. Each pair returns
all outstanding information to the same fixed station after 8,756 ticks.

For two operands X and Y, enter with label 4. The X scan writes X−1,
X−2, X−3 and X−4 modulo the width and returns `r = min(X,4)`. The Y
scan performs exactly r of its four possible subtractions and returns
4 precisely when `Y ≥ min(X,4)`. A change of a single initial site,
−2, gives entry 0. This skips every X subtraction, so Y instead gets
a request for four. All literal commands and the station clock stay
fixed.

## Using the results

```python
from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import report, trial

p, run = report((3, 2))
x, y = run.registers
assert x.writes == (2, 1, 0, 3)
assert y.before == 3 and y.writes == (1, 0, 3, 3)
assert y.after == 2 and p.hits() == []

p, original = trial()
s, edited = trial(edit=(3, 4))
assert p.row == s.row
assert p.hits() == [45966]
assert s.hits(flip=edited.flip) == []
```

The replay samples the packet, literals, four consecutive write cells,
neighboring ORs and return state on one actual Rule 30 orbit. With the
fast helpers built, run `python3 -m unittest discover -s tests -p
'test_double_tape_pent_arithmetic.py'`.

## Request and return labels

The four passes A, B, C, D are in chronological order. A disabled pass
copies its input. For each enabled pass, subtraction wraps modulo
`4^n` for n pairs. A failure is the first active subtraction attempting
to go below zero. Label 4 means there was no failure.

| Incoming label | Active passes | Return if a failure occurs |
|---|---|---|
| 0 | None | Never |
| 1 | B | 1 |
| 2 | B, D | 1 or 3 |
| 3 | A, B, C | 0, 1 or 2 |
| 4 | A, B, C, D | 0, 1, 2 or 3 |

The return on failure is the zero-based pass number. This matters for
the next request. In particular it can encode more than a success flag.
After one pair at most one active borrow survives. A higher zero pair
preserves its label, while a higher nonzero pair clears all borrows.

A train accepts any finite or infinite sequence of fresh registers,
supplied in advance. The measured return from each becomes the number
of attempts on the next. No sequence of computed labels is supplied.
For periodic bank sequences the entire infinite train has a single
finite patch and periodic exteriors. The general nonperiodic infinite
stream does not have a finite-encoding guarantee.

## Gate and detector geometry

All positions use two fixed precommands, one literal command and two
clock commands 140453. Bit 18 of the literal command is the only command
bit that depends on the supplied digit. In the last column the bits are
listed chronologically, with 1 meaning a complemented read.

| Digit | Precommands | Literal 0 | Literal 1 | First delay | Write polarities |
|---|---|---:|---:|---:|---|
| Bit 0 | 456135, 442164 | 405509 | 143365 | 3 | 1100 |
| Bit 1 | 160917, 425755 | 52369 | 314513 | 2 | 1010 |
| All higher | 136047, 485865 | 81290 | 343434 | 3 | 0100 |

The fixed outer payload consists of a ten-command entry map, one gate,
a ten-command intermediate map, another gate and a ten-command exit map.
The 40 commands give `5836 + 73 × 40 = 8756` ticks per pair. At a pair
starting at T, gate j in {0,1} sees its literal at tick T+689+195j and
site −321−90j. The first delay is measured from this cell along the ray
moving one site east per tick. All three later writes are consecutive.

For a finite train, project a chosen subset of terminal labels to a
Boolean result and pass through the closing map. The same 9,698-cell
stationary detector on sites −9698 through −1 then reports precisely
once for an accepted result. For N pairs in all registers, its only
possible firing tick is `8756 N + 13132`. The finite encoded patch lies
between a fixed period-101 west exterior and a blank east exterior.
The Lean proof covers every tick. The Python full replay checks through
all 24 closing keys plus another 404 ticks.

## Single-cell causal test

Use X=3 with n extra zero pairs and Y=2. Insert a fixed map between the
registers that sends 4 to 0 and preserves all other labels. Report Y
failure. Ordinarily the X phase stays at 3 across every high pair.
Y receives 3, writes 3 on its last pass modulo 4, and returns 2. The
report occurs at `8756 (n+1) + 28454`.

Now invert any one write of any high digit, keeping the initial row
unchanged and resuming Rule 30 immediately. A change to the first
write changes the X return to 4, hence Y gets 0. A change to any other
write changes the X return to 1, hence Y gets 1. The Y literal remains
2. Its fourth write becomes 2 or 1 respectively, the terminal state is
4, and the detector stays silent forever. This intervention is a
diagnostic. The ordinary transfer requires no intervention.

## Sharp limit at a cut

If a one-pass scan writes every intermediate result of k consecutive
debits on a little-endian word, it needs at least k+1 distinguishable
labels once the weight of the next bit exceeds k. This assumes the
continuation can use only the label and later literals. For prefixes
x and y with `0 ≤ x < y ≤ k`, append the same zero next bit. The high
write after y debits is 1 from x and 0 from y. Thus no two of the
k+1 prefixes can share a label. Retaining `min(prefix,k)` suffices,
and its update uses just the new digit and the current digit weight.

The physical five-state station attains this bound for k=4. A fifth
debit with all intermediate words visible would require another
distinguishable label, additional state elsewhere, or a change in the
one-pass assumption. The result leaves open other physical storage and
timing schemes. The present train consumes fresh inputs. It does not
provide unrestricted repeated updates of two unbounded registers.

## Checked statements

Build `lake build Rule30.DoubleTapePentOptimal`. Under
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic` see

* `Limb.send`, `Bank.written`, `Bank.charged` and `Bank.completed` for
  measurements, arithmetic and phase behavior.
* `Train.executes`, `Train.compiled`, `Train.exact_time` for the live
  handoff, periodic encoding and arbitrary finite report.
* `Code.physical`, `Code.pin`, `Code.data`, `Code.exact_time` and
  `Code.size` for two arbitrary naturals.
* `Trial.physical`, `Trial.one` and `Trial.causal` for the single-site test.
* `Optimal.physical` and `Optimal.sharp` for the sharp measured example.

The physical digit proofs are in `Rule30.Two.Feedback.Five.Fourth`.
The general scan bound and exact abstract update are
`Rule30.Two.DebitCut.necessary`, `.advance`, `.writes` and `.no_fifth`.
