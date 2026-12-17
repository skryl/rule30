# A one-site two-counter alarm

Watch physical site **−535** at every Rule 30 tick. Read the samples in
chronological order. On the [mixed literal installation](../tempo/README.md),
the eleven-bit word **01010101111** occurs exactly when a marked literal
has produced station state zero. An ordinary zero is silent. So is every
other label, including during a handoff or after a finite program ends.

If a marked literal starts at tick `u`, its spatial report appears at
`u + 1118`. The word starts at `u + 1250`, and the observer can report it
upon reading the last bit at **`u + 1260`**. The alternative word
**10101011111** starts one tick later on exactly the same events. The
observer needs no supplied pass boundaries, distances, bits or labels.

## Physical example

```sh
python -m research double_tape_pent_beat 1001 0110 --state 2
```

The successive states are 2, 3, 2, 0, 0. Only the third literal gives a
marked zero. Its word starts at tick 14017 and is complete at 14027. The
fourth literal returns zero again without firing. Changing only the initial
state to 0 produces states 0, 0, 4, 1, 1 and no alarm.

The Python observer computes the entire vertical column by exact
finite-cone evolution. The independent station label reader and the
spatial detector serve as test oracles. Neither enters the observer.

## Why the entire column is known

The Lean proofs are in the namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat`.

* `early` checks the first 1053 or 1118 samples of each release by
  verifying packed lower prefixes against the actual command loader.
  The samples depend only on the enable bit and the current literal.
* `middle` uses the trajectory of the returning signal on periodic
  stock. Exactly one stock sample changes, at tick 135 after a marked
  spatial zero. The site stays clear of all later moving lanes.
* `late` recovers the last 533 samples before the next release by
  triangular inversion. The seam is independent of both neighboring
  literals. A final release instead returns to periodic stock forever.
* `view` includes ten ticks of the following pass. `detect` checks all
  window starts, including the start of the run and both kinds of end.
  `live` and `report` cover arbitrary infinite and finite mixtures of
  these two literal lengths.

## A sharp width bound at this site

The negative control in `control()` uses literals 01010, marks 00110 and
initial state 3. Its two marked outputs are 2 and 3. No alarm ever
occurs, even when one replaces the termination by infinitely many
unmarked zero literals.

`Beat.minimum` proves that **every attainable ten-sample window** from
any finite or infinite mixed literal installation occurs in this one
finite negative control at some start strictly below 25534. In fact,
`Beat.false_alarm` works for any predicate of at most ten consecutive
samples, with witnesses in both the finite and infinite negative
controls. `Beat.language` identifies the two eleven-sample words above
as the only exceptions at that width. `Beat.yes_both` witnesses both
on a single marked literal 1 from state zero.

The proof copies the four ordinary or marked literal traces and the
universal seam, uses a full stock period for terminal windows, and
gives explicit matches for the windows overlapping the changed bit.
An exact Python replay of the first 25534 starts of the negative control
finds 953 distinct ten-bit words and 1530 distinct eleven-bit words.
The lower bound concerns consecutive samples at this site on this
family of rows. A different site, a clock, or longer memory lies outside
that statement.

## Two-counter interpretation and limits

`Beat.events` and `Beat.finite_events` read an arbitrary programmed sequence
of Boolean stages. For the two-counter compiler, `Beat.exact_time` and
`Beat.finite_exact` give the complete occurrence sets. The word for stage
`d` ends by the following absolute tick.

```
6201 * (5 + (d + 1)^2 + 2 * (d + 1)) + 365 * d + 1260
```

Here `d` is the compiler stage index. The counter step horizon uses the
existing `epoch` conversion. `Beat.finite_halts` realizes each bounded
two-counter question on a finite patch with common periodic exteriors.
`Beat.eventually` equates unbounded halting to occurrence on the existing
infinite installation. That installation can still need infinitely many
instance-dependent western cells. This result reduces the observation
requirement and leaves the finite-input universality question open.

```sh
lake build Rule30.DoubleTapePentBeatMinimal
python -m unittest discover -s tests -p test_double_tape_pent_beat.py
```
