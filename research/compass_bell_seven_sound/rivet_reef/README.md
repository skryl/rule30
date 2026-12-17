# A repeatable comparison with unbounded eastern delay

**Watch for 0010 at sites −3 through 0.** Its first appearance is
exactly the first missing high of the local 13-tick clock. For a
one-site test, watch for **00100 at site −11 over time**. Its first
appearance ends nineteen ticks later, when the receiver queue empties.

This [receiver](../../../Rule30/CompassBellApertureSevenSoundPortRivetReef.lean)
uses the same two-input test as
[Rivet Free](../rivet_free/README.md) on a different
western preparation. It operates on the [Canal](../../watch_head_canal/overview/README.md)
at phase 8. Every quiet contact restores the input conditions. The
same two sites can be read again thirteen ticks later, with **all**
their new data supplied by the ongoing evolution.

There is a single [perpetually quiet row](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefBoundary.lean)
of spatial period 533. For any k there are two rows agreeing with
it at **every site through k**, including the entire west. They have
blank right tails and differ from one another in a single eastern bit.
One stays quiet forever. The other loses a high after more than k
quiet contacts. This construction does not settle unbounded delay
for the original Rivet Free western preparation.

## What the clock reads

Start the Canal at phase 8 through site 0. Require site 1 low, and
if site 3 is high require site 2 high. The entire ray from 4 on is
unrestricted. Read words in increasing site order.

* **Contact** means 100 at −3 through −1. It occurs every thirteen
  ticks starting at zero, up to and including any first warning.
  Write A, C and B for the actual bits at sites 2, 3 and 4.
* **Warning** means contact with A high or B low. Three ticks later
  sites 0 and 1 carry the first 01. The bit at site 1 is the actual
  command input to [Meter Thirteen](../../watch_head_canal/meter_thirteen/README.md).
* **Beat** means 1001 at −4 through −1. These markers start at tick
  4 and recur every thirteen ticks up to and including the first
  loss. Site 0 is high on every such marker until the loss, when
  the marker still appears and site 0 is low.

The [three-step calculation](../../../Rule30/CompassBellApertureSevenSoundPortRivetReef.lean)
gives site 1 as A ∨ (¬C ∧ ¬B). Under the admission condition C ⇒ A,
this equals A ∨ ¬B. The only quiet triple is 001. The
[return proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefFlow.lean)
shows that a quiet triple restores the admission condition and also
A ⇒ C ∨ B for the following contact. This holds on unrestricted
continuations of the row. There is no date or index in any detector.

The [command and store](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefStore.lean)
give a second way to see what happened. Let D be the warning bit
at a contact T, up to and including the first warning.

| Tick | Physical observation | Receiver tape at command times |
| --- | --- | --- |
| T+3 | Site 1 holds D | 1 |
| T+4 | Site 0 holds ¬D on the beat marker | |
| T+10 | Site −2 stores ¬D | 1, ¬D |
| T+16 | Site −6 rereads ¬D as head | ¬D |
| T+23 | The tape empties exactly if D is high | Empty or 11 |

Substituting one bit at the write site changes the subsequent head
to precisely that bit. Either single input flip at a quiet contact
causes release. Every active contact reached after at least one
quiet contact has a [one-bit veto](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefEdit.lean)
among sites 2 and 4 that restores the next high. Later highs after
this last intervention are unrestricted.

## Four generated pairs

A separate [literal panel](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefPair.lean)
places 0x1C08 + 64a + 512b at sites 1 through 17, low bit first.
The controls a and b are literal sites 7 and 10. Every higher site
is free. After a first quiet comparison the new A is ¬a, C is
¬a ∧ ¬b and B is a XOR b. Thus the warning at the second contact
computes the implication a ⇒ b.

| ab | ACB at tick 13 | First 0010 | First vertical 00100 ends |
| --- | --- | --- | --- |
| 00 | 110 | 17 | 36 |
| 01 | 101 | 17 | 36 |
| 10 | 001 | Never | Never |
| 11 | 000 | 17 | 36 |

The 10 case enters the permanent return set by tick 18. The
[finite tables](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefTable.lean)
allow fresh values from the unrestricted east at every step.

## A real generated mark

Use the [Anthem sender](../../watch_head_canal/anthem/README.md) at
s = 41(8 + 13n), with n any natural number. Start the phase-zero
Canal through s. Place 0x1F5CBA9268729C low bit first at s+1
through s+53, followed by zeros. Change only s+49 to zero for
input 0. The receiver always starts in phase 8.

The cyclic tag program (1, 11) reads its first generated one in
slot 1 on positive input. On negative input the source empties
without a mark. The receiver's first warning, first lost high and
vertical alarm each exist exactly when the positive mark occurs.
On the positive run there are **190 + 129n quiet contacts**, followed
by triple 110 and the warning at **T = 2470 + 1677n**. The negative
receiver remains active forever. The delay varies with transmission
distance. The first mark is always at source command 1. This
is a fixed source family and leaves the general tag-halting problem open.

The [one-cell diagnostic](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefPatch.lean)
at T−4 keeps the arriving request 00010 on sites 4 through 8.
Raising only site 3 changes the upcoming triple from 110 to 001.
The modified receiver stays quiet **forever**, including both the
horizontal and vertical tests. The [guard proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefGuard.lean)
applies to every copy of the specified incoming packet at site
41. The edit is a separate experiment. Both normal runs use
ordinary Rule 30 from time zero.

## Reproduce

The [replay](compass_bell_aperture_seven_sound_rivet_reef.py) scans
the exact light cone at every tick. The horizon only bounds the
replay. The infinite silence statements are proved in Lean.

```sh
python -m research compass_bell_aperture_seven_sound_rivet_reef --panel 01
python -m research compass_bell_aperture_seven_sound_rivet_reef --sender 1 --n 2 --through 6000
python -m research compass_bell_aperture_seven_sound_rivet_reef --sender 0
python -m research compass_bell_aperture_seven_sound_rivet_reef --sender 1 --flip 2466 3
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_rivet_reef.py
lake build Rule30.CompassBellApertureSevenSoundPortRivetReefSignal
```

The [combined theorem](../../../Rule30/CompassBellApertureSevenSoundPortRivetReefSignal.lean)
uses namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Reef`.
