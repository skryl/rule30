# Chime reads an unbounded run at every tick

A cursor starts at site `−9`. On every raw Rule 30 tick it reads
five adjacent cells starting there. Pack those bits low end west into
an integer `v`. If bit `v` of `0x2504224D` is set, move one cell
west for the next tick. Otherwise stay in place.

Before moving, report whenever those five cells are `00011` in
west-to-east order. The report consists of the bits four cells west
and nine cells east of the cursor. For the positive trial below the
whole alarm reduces to **one word** `11100001100011` starting
four cells west of the cursor. No timer, input, program index,
register decoder or finishing date enters the observer rule.

The observer moves externally. All five bits steering it and the
entire alarm word come from one unmodified Rule 30 orbit. The
cursor itself has no physical implementation here. A stationary
detector for an unbounded run remains open. The stationary
[Splice Bell](../splice_bell/README.md) works with a finite program
and an installer using its length.

## What the monitor hears

For any infinite Splice tape, write operation `i` as mode `p`
and operand `b`. If the old register is `d`, the generated wire is
`c = b OR d`. A high mode keeps `c`, and a low mode complements it.
The rule above reports exactly `(p,c)` at tick `65 i + 13`, nowhere
else. It moves 27 cells west every 65 ticks, in single steps.
Every input has the same successful path. These numbers occur in the
proof only. For ultimately periodic tapes the initial row has a finite
encoding by Splice's periodic tail theorem.

* `PentaSpliceChimePrefix` and `Strip` certify a 119-cell strip for
  all programs and data. The proof uses the present mode and two
  consecutive operands. It checks the installed control by forward
  evolution and uniqueness of the shielded inverse.
* `Check` evolves the strip with an explicit bound on lost cells.
  A high right edge blocks the unknown cell just beyond it for one
  step. At the instruction tick the second half of the certificate
  uses only sites through `−5` in the packet frame. The generated
  wire at `−4` is excluded from the steering proof.
* `Scan` proves `Sync.every` by induction on the actual cursor
  recurrence. `normal` covers any tape, and `physical` instantiates
  a finite description when a periodic tail is available.
* `Word.literal` is stated as `Rule30.Penta.Splice.Chime.literal`.
  It proves the single 14-cell pattern equivalent to the positive
  trial on all legitimate runs.

## Real empty-tape halting and real retries

A period of `r` operations gives a cyclic tag table with `2r` rules.
Start with `[d, !d]`. The first rule of each pair is selected by a high
register, the second by a low register. Each rule knows which register
value activates it. It appends the new complementary pair, except that
a successful test on `(p,c)` makes its appendant empty. Any Boolean test
is allowed. There is no terminal phase in the table.

`Source.compiled` proves that an alarm occurs iff this cyclic tag
system reaches the empty tape. At operation `i` every actual pair of
consumed heads occurs literally at site `7−27 i` on tick `65 i`
and site `6−27 i` on the next tick. `Source.beginEmpty` proves
first-report timing down to the individual source step. The first
report at `65 i + 13` means the tape first empties at step `2(i+1)`.
`exhausted` uses the single alarm word for the test `p AND c`.

For a concrete family, each trial executes NOR, NOR, OR. All operands
are low except the first NOR of trial `n`, whose operand is high.
Repeat that period of `n+1` trials forever, starting with register zero.
The first `n` OR probes really run and report low. The high operand
forces a low result on its NOR. The *next* NOR generates a high register
and the OR probe then reports high from that register, with its own
operand still low. In the all-low control the two NOR operations
cancel forever and every OR probe stays low.

* The draining table first empties at step `6(n+1)`.
* For the same physical orbit a second table always regenerates the
  complementary pair. Every pair remains a genuine source pair, even
  after the first positive report. `Trials.active` and
  `Trials.authentic` show that the OR probe's actual consumed even
  head is high exactly for trials `k ≥ n`. The alarm word occurs
  exactly on ticks `195 k + 143` for those trials (`repeated`).
  Later reports use this continuing source. The draining table
  has already stopped.
* On the all-low control, raising just the generated low at site
  `−4−81 n` on tick `195 n+13` gives the identical infinite
  register and report sequence as the periodic high-operand program.
  `Edit.invariant` proves that the cursor follows the same path even
  under an arbitrary one-wire intervention. `Trials.changed`,
  `equalReg` and `equalRead` give the single-site comparison.
  The intervention is a causal check. The ordinary periodic input
  needs no external changes.

Every fixed periodic source in this family has one register bit and
finitely many phases. The delay varies with the chosen program.
The construction gives no universality result for this source.

## Reproduction

Run `python -m research penta_splice_chime --misses 4 --reports 5`.
The replay uses a sufficient finite western prefix, applies raw
Rule 30 on packed rows and runs the observer on every tick. It checks
both literal CTS evolutions and the independent one-wire replay.
The CLI counts bound only this finite check. The Lean statements
quantify over all ticks. Tests are in `tests/python/penta/test_penta_splice_chime.py`.
