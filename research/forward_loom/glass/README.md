# Two literal moving cells at every Queue command

For a cyclic tag program with a designated phase, take any command
bound k and input length L. One fixed layout for this program, k
and L puts the current head on a single moving Rule 30 cell. At
every legal nonempty launch through command k, that cell and its
immediate western neighbor are both 1 exactly when the current
phase is designated and the head is 1. This includes generated
heads after arbitrarily many sweeps. Neither cell needs a polarity
correction during the run.

The pair has a moving address. The theorem assumes a legal launch.
It does not claim that 11 first appears there, that other sites
are quiet, or that the pair stops a machine. The external reader
still supplies launch recognition and the site. Universality and a
general intrinsic halt detector remain open.

Import `Rule30.ForwardLoomGlassPhysical` and open
`Rule30.ForwardLoom.Glass`.

## Calibration

Use right-moving rays, so ray r at tick t is ordinary site r+t.
Start with the raw program table and strobe period P from
`Focus.Path.seed`. For command i let j = 3i and r = tap(j+1).
The singleton head dates are 5·2^j and 7·2^j in strobes. They differ
by 2^(j+1), so the rightmost disagreement is exactly r. A flip at r
in the initial row flips it at both dates and leaves all higher rays
unchanged. Hence r can be made 1 at the second date and 0 at the first.

Set ray r−1 to give the designated-phase bit at the second date.
Set ray r−2 to give 0 at the first date. More generally, for any
fixed Boolean rule f(i,b), these two rays can give f(i,1) and f(i,0)
at their respective dates. The next slot is at most r−3. Thus these
choices preserve all earlier slots. `Deck.push` proves the new clock
still has every dyadic tap and `Deck.all` proves simultaneous outputs.
The literal row at a high launch is 11 on sites r−1 and r precisely
for a phase match. If the head is 0, the eastern cell alone rules
out 11.

For any nonempty suffix v, adjoining v to a singleton shifts its
launch date by a multiple of 2^(j+4). The three rays all lie above
tap(j+4), hence their values are unchanged. `Local` even handles
an arbitrary row passing the corresponding complete Queue parse.
A successful parse certifies these concrete cells without assumptions
on the row's history.

## One physical word for the whole run segment

Set n = L + (p.width + 1)k + 1. Install slots 0 through n, age the
result by the initial launch rank, then set every ray below slot(n)−2
to a period-143 exterior. Above the table the tail is blank. The
encoding `code` has fixed start and fixed data length for each layout.
Only the initial launch rank is needed for the input. No source
transition, list of upcoming launches or mark result goes into the
layout.

* `visible` and `direct` use a single fixed reference clock with E = 0.
  No input word or launch rank is supplied to this external reader.
  All complete parse candidates of precision at most 3n+1 are exact
  at a legal launch. `saved` reads the literal raw table from that
  same physical row. `distinct` separates every input of length below n
  from every other input.
* `test` proves this capacity covers every command through k. The
  restricted reader has a unique positive wait and lands at the next
  physical launch. The proof identifies its marked high heads with
  the literal pair. `finiteCommands` states the result directly about
  ordinary Rule 30 evolution of `Encoding.row`. If only the local
  output is required, it suffices to take n = k. That smaller
  installation need not preserve the entire input.
* `Deck.full` and `allCommands` give one pointwise construction for
  every command without a horizon. The western tail may be nonperiodic.
  `coincide` proves each finite layout agrees with that construction
  on the whole retained half-line.

For the program (1, ε, ε) with phase 1 designated, n = 2 and input 1,
the finite data are `10010010000000010001` starting at −17.
The rays are −2, −7 and −15. At time zero the initial head is 1
and the phase is wrong. At ordinary tick 98, sites 90 and 91 are
both 1 on the first generated head.

## Interventions

`veto` flips either site at a genuine positive launch. Flipping the
tap erases all high parses. Flipping just the western neighbor leaves
the tap high but precludes every nonempty parse, at every address.
`later` shows that either edit prevents every command-aligned parse
at every subsequent legal launch time of the original trajectory.
These are comparisons with edited trajectories. The proof does not
assert all future local pairs on those trajectories stay dark.

`forward_loom_glass.py` builds small physical examples and samples
supplied events. The test suite includes the generated example by
ordinary fixed-site light-cone evolution. Explicit construction cost
grows exponentially with the layout depth and raw table length.
