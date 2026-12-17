# A race between two cyclic tag runs breaks a period-13 clock

**Watch for 0010 at absolute sites −3 through 0 on every tick.**
This reports exactly when the eastern tape empties before the
western tape. Each side runs the same cyclic tag table (10, 10, ε, 10).
Its starting tape is a finite stack of 10 pairs. A tie stays
silent forever.

The clock itself is local. **Sites −4 through −1 show 1001 exactly
once every 13 ticks**, first at tick 12. Site 0 is high on every
such pulse until the alarm. On the reporting tick the pulse is
present and site 0 is low. Watching for 10010 works too. Neither
observer needs to select a pulse or know either input length.

| Western pairs m | Eastern pairs n | First empty tape | First 0010 |
| ---: | ---: | --- | ---: |
| 3 | 2 | East at 3,547 | 3,613 |
| 2 | 2 | Both at 3,547 | Never |
| 2 | 3 | West at 3,547 | Never |
| 4 | 3 | East at 5,224 | 5,290 |
| 3 | 4 | West at 5,224 | Never |

Each row is made of **two disjoint inputs with a fixed seam**.
All sites at or below zero depend only on m. All positive sites
depend only on n. No comparison, minimum or winner enters either
half. On patches padded to a common size for m,n ≤ r, even a
predictor built specially for that size needs at least r+1 states
reading left to right or right to left. This distinguishes the
construction from the two defects of [Compare](../../watch_head_canal/compare/README.md),
where a finite automaton can observe their order directly.

## The two runs

Each four-command lap on a nonempty stack reads 1010 and writes
one 10 on the first command. The lap removes one pair overall.
The last lap can consume the very pair it just appended. After j
complete laps the live counts are m−j and n−j. On a side starting
with 2j pairs, all of its tape at that point consists of the j pairs
actually emitted so far. Thus both sides can be reading generated
symbols for arbitrarily many commands before the first exhaustion.

The [race simulation](../../../Rule30/CompassBellApertureSevenSoundPortMeetRace.lean)
takes the product of two ordinary CTS transitions. Its halt test is
empty east and nonempty west. The relation includes an absorbing
negative case once the west tape is empty. No claim of further
eastern tape decoding is needed in that case. This is a restricted,
decidable product of two sources. It does not simulate an arbitrary
single cyclic tag table or establish universality.

The passive cursor begins at tick 193. Read sites −3, −2, −1 to
distinguish the four command phases. At the first phase, sites 7
and 16 are the respective empty flags. Site −3 carries the literal
head of either nonempty tape and sites −3 and −2 carry 10 on a
write. The two tapes share these body bits. At the first exhaustion
the nonempty side's reported append is what its next command
would emit. The cursor stops there. Through an ordinary lap the
delays from those four commands are 1, 1, 1, 1,674. The local rule
runs throughout, independently of this cursor.

The [full tape read](../../../Rule30/CompassBellApertureSevenSoundPortMeetRead.lean)
uses a compressed representation. Number the phases q = 0, 1, 2, 3.
Compare each candidate with the periodic medium at phase (11+q) mod 13.
For k starting at zero, inspect these sites until the first difference.

| Tape | Candidate k |
| --- | ---: |
| West | 7 + q − 1,677k |
| East | 16 − (q mod 2) + 533k |

The first such k is that tape's residual count. In phases 0 and 2
the word is k pairs. In phase 1 prepend a zero and in phase 3
prepend a zero to k−1 pairs. This scan supplies the mathematical
tapes, never a control input. See [the exact physical fronts](../../../Rule30/CompassBellApertureSevenSoundPortMeetFrame.lean),
[the command correspondence](../../../Rule30/CompassBellApertureSevenSoundPortMeetRun.lean)
and [the generated tape and terminal flags](../../../Rule30/CompassBellApertureSevenSoundPortMeetWrites.lean).

## Why the clock is exact

Put T(k) = 193 + 1,677k. The eastern side carries one ordinary
packet at distance 533n + 82. Every 129 ticks it advances 41 sites.
Alone it produces 0010 at T(n) + 66. The western side is prepared
by left-permutive inversion in the undisturbed medium. Its target
at T(m) is the ordinary background with only site 7 flipped high.
Its rightmost difference starts at 7 − T(m) and moves right by one
site per tick. This installation programs the western deadline
using m. It requires an input-dependent inverse computation.

If n < m the whole receiver is strictly east of the western
difference through the alarm. If m ≤ n the west and east fields
remain separate until T(m). At this tick the entire combined
row equals the eastern-only run with **just site 7 flipped**.
The resulting eleven-site prefix 0x756 is locked at phase 11.
The western half returns to the ordinary medium and 0010 is
excluded forever. A diagnostic clearing that one high restores
the whole eastern-only run and its first alarm at T(n) + 66.

During the preceding eleven ticks even site 0 can depart from its
unperturbed values. The clock claim is specifically about the 1001
pulse and its output at that pulse. A [34-bit cone](../../../Rule30/CompassBellApertureSevenSoundPortMeetWindow.lean)
checks the entire passage and proves that no pulse moves or loses
its high. The [clock proof](../../../Rule30/CompassBellApertureSevenSoundPortMeetClock.lean)
and [alarm proof](../../../Rule30/CompassBellApertureSevenSoundPortMeetAlarm.lean)
cover every intervening tick, with no timeout on silence.

## Reproduce

The [encoding](../../../Rule30/CompassBellApertureSevenSoundPortMeetCode.lean)
parses two stack tapes separated by 00. The exterior periods are
533 to the west and 1 to the east. The western patch uses a
conservative 533(16 + 129m) cells and the eastern patch 533n + 98.
Each side may separately extend to a larger count with unchanged
exterior. [The state bounds](../../../Rule30/CompassBellApertureSevenSoundPortMeetRaw.lean)
apply directly to the physical bits.

```sh
python -m research compass_bell_aperture_seven_sound_meet 3 2
python -m research compass_bell_aperture_seven_sound_meet 2 3 --limit 8500
python -m research compass_bell_aperture_seven_sound_meet 2 3 --release
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_meet.py
lake build Rule30.CompassBellApertureSevenSoundPortMeetRaw
```

The replay checks a finite prefix. The proofs in namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet`
cover all counts and the unbounded silent continuation.
