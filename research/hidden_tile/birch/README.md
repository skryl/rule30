# Indefinitely rearming a stationary Queue receiver

Site 0 can receive arbitrarily many successive pairs of commands in
one autonomous Rule 30 evolution. A single fixed pattern reports
every marked launch. Each pair starts a new job with two-symbol tape
ab, appendants (ε, 1) and mark phase 0. The first command comes from
the original tape. The second comes from the generated head, when
present. A later job can begin even after both commands reported.

* **Finite lists** use the same two periodic tails for every input.
  An N-job list needs a patch of 4811 + 105644 N cells, including
  guards. After the last job the detector stays silent forever.
* **Indefinite repetition** works for any fixed ultimately periodic
  sequence of subsequent jobs. A single pair of periodic tails
  works for all four choices of the first job. This separate
  existence proof allows very large periods.

The jobs are prescribed in the initial row. The construction does
not pass a generated symbol from one job to the next or simulate an
unbounded tape of one cyclic tag machine.

## Physical readings

Job i starts at tick 26411 i, with i starting at zero. The table
gives times relative to that tick. The moving reader has period
two, shape [0,1] and a single raw appendant bit. All three tape
parses use actual moving bands in the ordinary orbit. The reference
rows for testing candidates come from the [Reed](../reed/README.md)
calibration for ab. The proof needs no claim about a global moving
clock beyond the observed bands.

| Tape | First launch | Writer launch | Last launch | Last tape | First train | Second train |
| --- | ---: | ---: | ---: | --- | --- | --- |
| 00 | 0 | 6 | 54 | empty | absent | absent |
| 01 | 0 | 6 | 790 | 1 | absent | 4710 |
| 10 | 0 | 2 | 50 | empty | 275 through 4097 | absent |
| 11 | 0 | 2 | 786 | 1 | 275 through 4097 | 4346 through 4710 |

All train spacings are fourteen ticks. Site 0 stores a at tick 700
and b at 4701. Nine ticks after each sample the fixed detector
reports exactly when the sample is one. The detector tests
**0x2a36242 at sites −2 through 23**, low bit first, on every tick.
A first train contains 274 reports. The western reset already affects
the expanded detector at 4111 and excludes that tick.

[State.transcript, Ready.moves and State.samples](../../../Rule30/HiddenTileBirchRead.lean)
give the parses, the unique raw waits and the mark equivalences.
[Birch.encoded](../../../Rule30/HiddenTileBirchCode.lean) states the entire
detector trace on the encoded row. In particular the 21700 ticks
of reloading between successive active intervals are all quiet.
[State.finished](../../../Rule30/HiddenTileBirchChain.lean) proves the
permanent terminal silence for finite lists.

## Intervene at any one job

Each comparison flips one physical cell and continues with ordinary
Rule 30. At the changed launch all positive head parses disappear,
even among arbitrary longer tapes. The full detector history becomes
the one predicted by replacing only the specified job in the list.

| Tape | Contact | Tick | Site | Equivalent report history |
| --- | --- | ---: | ---: | --- |
| 01 | Writer | 6 | 72 | 00 |
| 01 | Generated | 790 | 849 | 00 |
| 10 | First | 0 | 77 | 00 |
| 11 | First | 0 | 77 | 01 |
| 11 | Writer | 2 | 71 | 10 |
| 11 | Generated | 786 | 849 | 10 |

For example, the generated-head edit on 11 preserves all 274 early
reports, removes all 27 later reports in that job and leaves every
following job available. Editing the first head on 11 preserves the
second command with a later onset at tick 4710.

[Ready.initialSite, Ready.writerSite and Ready.childSite](../../../Rule30/HiddenTileBirchContact.lean)
identify the physical tap, its polarity, and the loss of positive
parses. [vetoFirst, vetoWriter and vetoGenerated](../../../Rule30/HiddenTileBirchStream.lean)
quantify over both the preceding and following lists and every tick
of the comparison.

## Installation

Read the input in successive pairs, with a trailing zero for odd
length. Each active patch uses the same clock from Reed on sites
−4712 through −1. The upper 4789 cells are the Reed spacer, raw
Queue field and zeros. The taps at 77 and 45+d contain a and b,
where d is 24 for a one and 21 for a zero. Changing b in the first
job changes exactly one initial cell. Changing a when b is one
also changes exactly one cell. Later jobs enter through the western
inverse and can require many initial cells to change.

Build the finite list from the end, initially using the alternating
stripe on [−22,4789), with a one at each even site. For every job
prepend two inverses of the [Restart](../restart/README.md) type.

1. Invert the later target for 21700 ticks with pair stream 2,1,2,1
   repeating. The right endpoint retreats to −16911. Extend from
   there through −2 with the alternating stripe.
2. Invert this result for 4711 ticks with the common Reed pairs at
   sites −4712+t and −4711+t for 0 ≤ t < 4711. Append the active
   patch to reach the exclusive endpoint 4789 again.

Only the initial data are inverted. [Ready.safe, Released.next
and Released.quiet](../../../Rule30/HiddenTileBirchLoad.lean) verify the
required pair histories and complete reloading directly from the
autonomous rule. The exterior periods indexed outwards are 01 on
the left and the low-first 26 bits of 0x1ca53f4 on the right.

## Repeated use without a last job

Each new inverse at site i reads the next job's row only from
i + 26411 through 4788. Consequently every fixed initial site
stabilizes after finitely many jobs, even for an arbitrary infinite
sequence. [Aligned.later and Aligned.reports](../../../Rule30/HiddenTileBirchFeed.lean)
propagate the resulting initial row at every stage.

Suppose the subsequent sequence repeats with period p jobs after
n exceptional jobs. The western half has a common temporal return
at U = 26411 (n + 1) with interval V = 26411 p. Two adjacent
histories of length U + V determine the next history westward.
Among 2^(2(U + V)) + 1 such pairs two must coincide. This gives
a finite bound on the initial western patch plus its period.
[Returns.exterior](../../../Rule30/HiddenTileBirchTail.lean) proves this
bound. Changing the first job leaves the western installation
identical below site 45, so the same exterior works for every
first job. [rearm](../../../Rule30/HiddenTileBirchLoop.lean) constructs the
encoding from the repeated pair of histories.
[recurring, Aligned.samples, Aligned.writer and Aligned.generated](../../../Rule30/HiddenTileBirchAgain.lean)
certify indefinite operation, including survival of all later jobs
after either of the two later interventions at an arbitrary stage.

## Replay

Import Rule30.HiddenTileBirchAgain. The numerical replay covers the
finite-list construction. It samples the full light cone at every
detector tick and checks all 9501 cells of each exposed active
patch, the terminal stripe, and the two memory samples of every
unedited job. No boundary cells are supplied during evolution.

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_birch 01111000
python3 -m research hidden_tile_birch 101101 --flip 1 child
~~~

The first command sequence gives 576 reports across four jobs. The
second changes site 849 at absolute tick 27197, preserving 549 reports
including the final job's generated command.
