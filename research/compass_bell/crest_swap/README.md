# Replacing an earlier calculation at a generated head

[Borrow](../crest_borrow/README.md) reduces each genuine Grid
pass to a live carry. **Swap** implements the same pass recurrence
using [Turn](../../hidden_tile/turn/README.md). At any one sample a single
replacement bit can stand in for the entire earlier calculation
of another input. The ordinary simulation never edits a site.
This substitution is a theorem about separate diagnostic runs.

The entry point is `Rule30.CompassBellCrestSwapStream` in
`Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap`.

## Exact substitution

Let a and b be Grid inputs of equal height h. Choose i < h.
Assume their two remaining quotients at i agree, separately for
each operand. Their earlier tally digits can be different.
Their sample for pass i therefore reaches the same command j,
tick and physical site. The site holds the actual binary CTS head.

Keep the entire reached row of a except for this one cell.
Set the cell to the head reached in b. Run ordinary Rule 30 from
the modified row. Theorems `continuous`, `laterHead` and
`sameReport` prove all three properties below.

* The western rows through the contact agree. After t more ticks
  they still agree through the initial contact site minus
  59·floor(t/78) minus (t mod 78), until all Turn gates have run.
* Every later sample on this calculation has exactly the head
  from the other source tape. At the sample the western rows
  through that head agree again.
* The stationary detector agrees with b at every future tick,
  including the entire final transmission and all later times.

With u and d the common quotients, either forced bit v gives
the exact test u < d + v at the unchanged deadline. No other
tick can report (`control`). All cells strictly east of the
sample may also change arbitrarily (`onward`, `verdict`).

## Ordinary runs

Use the same L = J(h)+1 gates and source language as Borrow.
Replace the action of each individual gate by its two-value
Turn description. The installer reads no carry. The fixed
193-cell detector reports at T = 5520 + 5926·L exactly when
the marked source halts. The patch length is
23138 + 24623·L + 2·|input| + 2 with fixed periods 2 and 1.
The passive suffix still makes the full history unambiguous.

Each sample before the final candidate is at a source command
j = 18s + 3. The tick is 78(s+1), and the site is
859 + 919·L − 59(s+1). Command times are 26j for j < 3,
then floor((13j+195)/3) through the predecessor of the final
candidate, then T−1 at the candidate and one tick per command
on the negative tail. Thus the timetable still includes a long
fixed final transport delay. `init` and `functional` give the
single-valued simulation. `head` uses a fixed window at every
marked phase. `literal` identifies site −1 with the final
candidate. `terminal` verifies both causal choices there.

On the arbitrary head sequences of Borrow, `commonVisit` proves
that all equal-length strings share one calendar. Their successive
generated bits occur at the very same commands, ticks and sites.
These samples help establish the invariant. The detector itself
requires no moving probe. This applies to the Grid input language
and table. The final candidate time still depends on input height.

## Replay

Use the compiled exact orbit tools for the larger cases.

    python -m unittest tests.python.compass_bell.test_compass_bell_crest_swap
    python -m research compass_bell_crest_swap 2 0 0 --swap 1 0 1
    python -m research compass_bell_crest_swap 2 0 1 --swap 1 0 0

The program compares the literal source traces with physical
cells and checks the fixed detector from tick zero to T, separately
before and after the one-cell substitution. It excludes every
earlier match using the detector's 64-bit prefix and tests all
193 bits at the deadline.
