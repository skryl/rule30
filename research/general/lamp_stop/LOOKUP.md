# Signed lookups at stationary sites

[Octave](OCTAVE.md) can now hand a computed bit to a row of
variable-speed instructions. Each stage has its own arbitrary input
word and table. At a fixed site the first 17-cell marker contains
the selected table bit. That very cell sets the speed of the next
stage. The final site is always zero.

[Lookup.result](../../../Rule30/LampStopOctaveLookupMachine.lean)
works for every finite list of stages, any launch state, any Octave
command sequence and any Boolean function of its final register.
The initial row is blank sufficiently far east and has period 40,596
sufficiently far west. The first-marker convention needs an observer
that remembers the first hit. A later marker of the opposite type
has not been ruled out. This is weaker than the all-time alarm on the
three-instruction machine.

## Operation

Supply a word of length n with k ones and a table indexed from 0
to 2n. The incoming live bit d chooses the address.

| d | Address | Effect of each one on travel time per cycle |
|---|---|---|
| 1 | n−k | −34 ticks |
| 0 | n+k | +34 ticks |

A zero leaves travel time unchanged. The table supplies the next d.
The word and table can vary independently at each stage. A fixed
leading one [separates both address banks](../../../Rule30/LampStopOctaveLookupBank.lean)
even for zero data ones. For example a binary counter X can be
scanned by Octave. Its zero test chooses between two different
functions of an independent tally Y. The same two tables work for
every tally with that input length. Only integer arguments in those
finite banks need to be supplied.

## Why the selected pulse reaches a fixed site

The [elementary cycle](../../../Rule30/LampStopOctaveLookup.lean)
has two bare reads and two unary commands in 12,354 cells.
A bare read inverts d in 871 ticks if d is one, 905 otherwise.
A unary command takes 3,742 ticks. For a counted one each bare
read is followed by inversion. For a zero each is followed by
hold. Both cycles restore d. The neutral cycle costs 9,260 ticks
and moves left by 3,094 sites in laboratory coordinates. Repeating
a counted cycle 91 times changes the elapsed time by exactly 3,094
ticks relative to neutral. The table uses a balanced gate of two
bare reads, one literal and one hold.

Let p be the pitch of one complete table entry in neutral cycles.
For the last stage p equals one. Repeat each input cycle 91p
times. At address a the weighted portion has moved left by
3,094p(92n−a). Passing a complete entries then consuming one
literal gate brings the total to 3,094(92pn+1), independent of a.
The time spent is 9,260(92pn+1) + 12,354p(a−n) ticks.

For [nested stages](../../../Rule30/LampStopOctaveLookupProgram.lean)
each entry has a literal followed by a copy of the remaining program.
A compensating copy of its first weighted portion, with reversed
sign, ensures the complete entry moves the same distance for both
signs and every payload. The pitch for an enclosing stage becomes
2 + (184n+1)p. Stations are laid out backwards from the final
site zero by adding the distances above.

The entries preceding the selected address also execute. The
installation contains the other continuations and their compensating
sections. The construction expands multiplicatively with the number
of nested tables. It uses one bit of control between stages and
makes no claim of an autonomous unbounded counter update.

## First hit and causal test

[Shield.early](../../../Rule30/GridRevisitPhaseDelayShield.lean)
covers all ticks preceding the handoff from Octave. The
[station proof](../../../Rule30/LampStopOctaveLookupStation.lean)
then excludes both marker types up to the chosen arrival. It also
gives a live register at that instant. The [intervention proof](../../../Rule30/LampStopOctaveLookupEdit.lean)
assigns either value to the one generated cell there, leaving every
other cell as it was. Subsequent first reports agree with starting
the remaining stages with that value. Their dates can change.

## Direct replay

Use an empty Octave command prefix to keep the cones small. Each
argument after the launch bit has the form `DATA:TABLE`. An empty
word with table `1` generates a one on the first stage. The next
word is `1`, with table `100`.

```sh
make orbit_fast
python -m research.general.lamp_stop.octave_lookup 0 ':1' 1:100 --scan
python -m research.general.lamp_stop.octave_lookup 0 ':1' 1:100 --scan --flip 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_lookup.py
```

Both AVX-512 runs observed 0 at tick 2,290, site 290,836 and
1 at tick 11,550, site 287,742. The second run flipped that
generated one once after sampling it. The two first reports at
site zero were as follows.

| Run | Selected address | First tick | First bit |
|---|---|---|---|
| Ordinary | 0 | 860,376 | 1 |
| One-cell edit | 2 | 885,084 | 0 |

The scan checks both 17-cell patterns every tick from zero using
a horizon calculated from the lengths alone.
