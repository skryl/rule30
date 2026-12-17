# Every occurrence on the two-contact oscillator

Echo uses the Choral installation and Lilt's temporal word
`10100111101` at the single fixed site −8720. Let `H(t)` indicate an
occurrence ending at tick `t`. Let `P = 149221`. Compare only complete
windows. All tests below run at every tick without a launch phase.

* A disagreement of `H(t)` and `H(t-P)` identifies a zero operand from
  the second turn onwards.
* A disagreement of `H(t)` and `H(t-3P)` is exactly one of three copies
  of a literal high data bit in the Peal code.
* To recognize a marked reply, require `H(t)` and `H(t-P)` both false.
  Also require a one-turn disagreement ending at `t-P` or `t-2P`.

These predicates inspect at most four eleven-bit windows. The last
predicate is `Echo.report`. It finds **every** live marked reply exactly
613 ticks after the second contact. It completes 31291 ticks before
the full Oak word-pair report. The reported bit is checked on the
ordinary tag system by `Echo.source` and on the physical heads by
`Echo.contact`.

## Why only four small windows suffice

`Echo.installed` and `Echo.edited` prove the full occurrence history for
arbitrary operand streams. For windows starting at offset 9218 within
each turn, `H` is the complement of the actual returned selector. All
other offsets have one fixed occurrence history across all operands
and both selector values. This includes windows crossing a boundary.
In particular, lag comparisons discard all other occurrences.

The two-contact result is XNOR. Hence a selector change signals a low
second operand. A pair of high returned selectors signals a marked
joint high. In the Peal code every possible high pair is preceded by
a low fresh operand one or two turns earlier. Its change identifies
the relevant window without a supplied launch time.

For a literal word `w`, each one at index `n` gives exactly three
lag-three disagreements ending at `447663*n + 755333 + P*i`, with
`i` equal to 0, 1 or 2. This is the complete set even for adjacent
ones. `Echo.encoded` uses the same Encoding for every input width and
one extra turn to include the last complete triple. It preserves all
reports through a prescribed margin and gives the existence equivalence
for all time. The uncut version has the complete history for all time.

On any data turn, either single tap edit toggles exactly its three
lag-three events. It changes every later selector and flips every later
mark with a high fresh operand. Two edits cancel in these tests. See
`exclusive`, `contacts`, `laterReport`, `singleTest` and `stillChanges`.
The changes are diagnostics on separate runs.

For an arbitrary unencoded Chime operand word, `Echo.general` uses
three windows to recognize the start of each run of marks. One fixed
high is prepended to the physical operands so there is always a prior
window to compare. The initial selector is low, and this high leaves
it low. This variant uses the uncut installation. It recognizes the
same Chime target and makes no claim of general cyclic-tag universality.

## Independent replay

Run `python -m research compass_bell_crest_tempo_field_carry_echo 11`, then add
`--edit 0 1 0` for a diagnostic. The occurrence-history decoder uses
set differences at the three specified lags and has no turn boundaries
as input. The raw histories and full Oak reports provide independent
checks. In the two-one test a single change removes the first three
data events and moves the two marks to the second group.
