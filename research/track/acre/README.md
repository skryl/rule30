# A simultaneous write and a delayed read of an eight-rule tag tape

A single ordinary Rule 30 run holds two complete, successive tapes of the
eight-rule source. The first appears at tick 40 and the second at tick 44.
Every variable site in the second tape has a causal route to a later command
or one of its two output symbols. The complete next tape emerges as those
commands execute. An input of any finite length works. The construction
reserves space for this particular pass in advance.

The Lean entry point is
[`Rule30.TrackAcreFinal`](../../../Rule30/TrackAcreFinal.lean), in namespace
`Rule30.TrackAcre`. The main result is `exact_tapes`.
[`TrackAcreScope`](../../../Rule30/TrackAcreScope.lean) gives a positive,
a negative and a counterexample for the fixed detector.

## What is being simulated

The eight appendants are those of `Track.machine [true,true]` after the
ordinary two-phase compilation. A source bit is encoded by the eight-cell
word X0 = `10000000` or X1 = `01000000`. A Y0 is `001000000000` and a Y1 is
`000100000000`. An epoch removes the entire tape present at its start, one
bit per source command. The reference check executes the literal commands.

For every useful word $w$ of length $m$, form the source input by replacing
each $a$ in $w$ by `00a0`, then appending `0`. This gives a word of length
$4m+1$. Expand the useful bits by $0\mapsto0$ and $1\mapsto11$ to get $E$.
Write $E_{\rm even}$ for the symbols with indices $0,2,4,\ldots$.
The three source tapes in the theorem are as follows.

| Source epoch | Tape | Physical observation |
|---|---|---|
| 4 | X of $E$ | All groups on row 40 |
| 5 | Y of $E$ | All groups on row 44 |
| 6 | X of $E_{\rm even}$ | One output position at each later command |

One group offers two X slots and two Y slots. Every slot has all eight or
twelve raw bits. An absent record is all zero. To describe a source tape,
read groups in input order and omit all-zero slots. This description does
no work for the CA. The blanks, the phase and the decisions to retain or
skip a symbol all arise in the orbit.

The earlier [stream construction](../ribbon/README.md) had overlapping
generation and consumption. Here every X and Y write finishes before the
first command. The final X stream is time distributed. Recovering all three
source epochs still requires calibrated coordinates. The fixed detector
below has no clock input.

## Installation and dates

For an index $i$ starting at zero, define

$$
J_0=1,\qquad J_1=58,\qquad J_{i+2}=58+97904\cdot13^i .
$$

Set $n=2$ for an empty word and $n=J_{m-1}+2+6m+2$ otherwise.
The finite patch occupies sites 1 through $13556+8085n$. It has the
533-cell western medium in phase 275 and a blank east. The `code` encoding
has the same two periods and patch origin at all lengths. Its input site,
time of use and read position for each $i$ are

$$
p_i=13419+8085n-285J_i,\qquad
t_i=195J_i-1,\qquad z_i=p_i+t_i .
$$

The useful bit is present positively at $p_i$ on row zero. The remaining
cells are constants or signed copies of one input bit each. In particular,
`wired` and `layout` permit a direct implementation with only two templates
per length. Prepare just the all-zero and all-one rows. On the interval
$(p_{i+1},p_i]$, take the template selected by $w_i$. Use zero as the lower
cut on the last finite interval. The period is identical in both templates.
No template depends on a mixed word, on the incoming length parity or on a
future computation. `reference` independently computes the mixed board by
advancing the older five-state construction 275 ticks. The optional
`--compare` check compares the complete finite patch and both periods.

For $m=2$, the width is 611,846. For $m=3$, it is 792,214,196. This steep
growth comes from conservative spatial separation and a deliberately
repeated phase of the western medium. The large cases are symbolic theorems.
The command-line replay requires `--large` to allocate a board with $m>2$.

## How the bits move

In the table, offsets are relative to $p_i+t$ on row $t$. The X1 site of
the first group uses the first offset shown in its column. All other groups
use the second offset.

| Tick | Offset 0 | Offset −1 | Offset −2 or −3 |
|---|---|---|---|
| 40 | X0 | extra X1 | X1 at −2 for group 0, −3 otherwise |
| 44 | extra Y1 | Y0 | Y1 at −3 for every group |

For a useful letter $a$, the X signal triple, from east to west, is
$(!a,a,a)$. The Y triple is $(a,!a,a)$. All remaining slot bits are fixed
zeroes. The exact coordinates appear in `Xfirst`, `Xmore`, `Yfirst`, `Ymore`
and the replay's `plates`. The proof checks these bits in a common
223-cell neighborhood. Its eastern part is fixed by the five-state
medium. Its western four bits follow from the reversibility of the
leftmost influence. A return of the eastern flank preserves the XOR
difference at the next western depth once the shallower depths agree.
Applying that comparison twice cancels the difference. Three such
doublings give the factor eight in $97904=8\cdot12238$. The key lemmas are
`shift`, `period`, `recurrence`, `known` and `panel_all`. A short independent
script reconstructs both numerical tables used in the proof.

At $(t_i,z_i)$ the incoming raw bit is $a=w_i$. The raw bit at $z_i+5$
is the parity $P$ of the number of preceding expanded records. Three
ticks later, positions $z_i+2$ and $z_i$ carry $!a\land !P$ and $a$.
At age six the outgoing phase at $z_i+1$ is $P\mathbin{\mathrm{xor}} !a$.
Thus a zero may be skipped. A pair of ones always contributes one retained
one. The phase determining the next choice is already in Rule 30.
`from_Y` starts the later read directly on the complete row at tick 44.

## Causal comparisons

These are separate experiments. The unedited proof does not invoke an
intervention.

* **Four ticks of independent writing.** Change only the three X sites per
  group, with simultaneous free choices at all $m$ groups. In every group
  after the first, the four ordinary Rule 30 ticks map $(a,b,c)$ to
  $(!a,!b,c\mathbin{\mathrm{xor}}(a\land b))$. In the first group the
  condition for toggling $c$ is $a=b$. Both are permutations. For a legal
  replacement of any useful word by another of the same length, the entire
  new X and Y plates, padding included, agree with the two reference source
  tapes of the replacement. See `formula`, `transmit`, `distinct` and
  `alternate`.
* **Delayed independent reading.** Overwrite the three Y sites per group
  at tick 44 without changing any other cell. All $8^m$ assignments remain
  distinguishable on the $m$ later triples consisting of the command,
  retained X0 and retained X1. The three signals lie at offsets
  $0,-1,-3$. Their eastern cone edges arrive at exactly those three
  contacts. The first differing group and then its eastmost differing
  signal force a difference there by left permutivity. See `independent`
  and `useful_output`. This does not require decoder access to the earlier
  rows.
* **Direct X-to-command comparison.** For a tick-40 intervention use
  the same command and output bits, plus the real padding bit at $z_i+1$
  at age three. It is index 4 in the output bank and is zero in an ordinary
  execution. It resolves the offset −2 in the first group. The theorems are
  `survives` and `read_sites`. For the two-letter example `01` the full read
  has 64 outcomes under 64 assignments. Dropping this padding bit gives
  only 48. These counts concern raw probes. Arbitrary triples need not
  encode valid symbols or leave the controller intact.
* **A clean deletion at delivery.** For a one with an odd number of earlier
  expanded records, erasing the received command alone makes the entire
  later row equal to the ordinary alternate run on a zero at that input.
  Its X output agrees with a full pass on the Y tape shortened by removing
  the optional Y1. This comparison also holds for a wider diagnostic
  replacement at tick 8, which changes just the optional Y1 among the
  earlier measured records. The wider band can contain many changed
  physical cells. See `singleton`, `convergence`, `delayed_deletion`.
  The X and Y snapshots already written in the original run remain on
  record in the delivery experiment.
* **An early single-site limit.** Toggling only $p_i+8$ at tick 8 flips
  the later command and its two-tick copy. It can damage a subsequent
  copy or the final gate. For example, `11 --early 0` yields commands
  `01` and two-tick copies `00`. For `01 --early 1` the gate stays low,
  whereas `01 --erase 1` raises it. Only the local effect of the isolated
  early edit is asserted in `interrupted`.

## A fixed alarm, with a restricted halting language

The spatial word `0010` on sites −3 through 0 is tested at every tick.
The first possible detection on the positive family occurs at
$42156+25350n$. The negative family is silent forever. Define $S(a)$ by
replacing each zero of $a$ with `001` and each one with `11`. The theorem
`correct` covers both of the following languages.

* $w=S(a)$ with $|a|$ a power of two. The expanded tape has a power-of-two
  length and repeated halving drains it.
* $w=S(a)\,01\,S(b)$ with arbitrary $a,b$. The expanded tape has length
  $4k+3$ and ones in every position $4i+2$. It reaches a nonempty cycle.

A more selective causal test uses
$w=S(a)\,01101\,S(b)$ where $|a|+2+|b|$ is a power of two. Change the
second digit of `01101` at delivery. The later zero two groups away keeps
its own raw zero but now contributes an X0. The original source halts and
the alarm fires. The shortened intermediate source loops, and the altered
orbit has no alarm. The ordinary alternate useful word is
$S(a)\,00101\,S(b)$. See `next_zero`, `verdicts` and `demonstration`.

The detector is a length-parity test. For arbitrary words that test is
insufficient. For example, `10` really halts but never triggers this
receiver, as proved by `counterexample`. The construction offers one
unbounded write-and-read pass. It has no feedback path for indefinitely
reusing the outgoing X stream, no general halting equivalence and no
universality claim.

## Reproduction

Run these commands from the repository root.

```sh
lake build Rule30.TrackAcreFinal
make orbit_fast preload_fast
python3 -m research.track.acre.track_acre 11 --compare --alarm
python3 -m research.track.acre.track_acre 01 --compare --ranks --alarm
python3 -m research.track.acre.track_acre 01 --erase 1 --early 1 --alarm
python3 -m research.track.acre.check_plates --long
python3 -m unittest discover -s tests/python/track -p test_track_acre.py -v
```

| Useful input | Source input | X, Y, next X lengths in bits | First alarm through 1,918,056 |
|---|---|---|---|
| `11` | `001000100` | 32, 48, 16 | 1,918,056 |
| `01` | `000000100` | 24, 36, 16 | none |
| `01`, delivery edit | same initial row | 24, 36, 8 | 1,918,056 |

For both ordinary examples the raw sites at tick zero are 611,424 and
595,179. The corresponding command dates and sites are
$(194,611618)$ and $(11309,606488)$. The all-tick replay is finite.
The infinite negative conclusion comes from the oscillator invariant in
Lean. The `--long` local check runs 489,810 inverse steps for the third
group without allocating the whole third board.
