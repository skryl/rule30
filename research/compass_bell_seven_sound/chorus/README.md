# A generated Siren bit breaks a 13-tick cycle

For **every marked cyclic tag system** a source mark is equivalent
to a guarded oscillator break at a genuine selected command of
[ordinary Queue](../../compass_queue/overview/README.md). A single mark gives infinitely
many such contacts on one unedited orbit. The tap feeding the
oscillator is the actual generated head. A one-cell intervention on
that ray can veto the report even before the bit reaches the front.

There is a sharp limitation. The four sites stay fixed for each
13-tick experiment. Their position changes from command to command.
An external restarting reader must authenticate the command. An
exact earlier copy of the panel, guard, and even the entire moving
half-row occurs on the same orbit at a spurious appointment. Every
input has arbitrarily late false reports, including the empty input.

## The receiver

Let q be the trigger site. In the preparation, sites q−29 through
q−1 carry 0x0f4b964b in increasing order from the low bit. No
condition is needed on the exterior. Read the same four ordinary
sites q−16 through q−13 on every tick. Both trigger values give

```
0011 1110 0001 1011 1010 0011 0110 0101 1101 1001 0111 1100 1010
```

At tick 13, a low tap restores 0011 and a high tap gives 0010.
This is a full turn of the [Sound](../overview/README.md)
oscillator, starting at its phase 12. The western bits are part
of the Queue trajectory. There is no edit to start the trial.

The readout checks the four-site trace through tick 13 and six
initial guard bits, at offsets −11, −8, −7, −4, −3, −1 from q,
respectively 0,0,1,1,1,0. It never reads q. On **any** starting
row, a passing trace with this guard implies a high tap. In the
proof the two eastern panel cells constrain the evolution immediately
east of the panel. Only 64 initial assignments remain with a low
tap, all ruled out by a kernel check. Without the guard there are
764 compatible low-tap assignments in the same calculation.

## Delivery through the Queue

[Siren](../../compass/siren/README.md) codes an ordinary letter as b000. A mark
appends 0110, whose future consumption writes two copies. Number
commands from zero and inspect command k = 12i+1. This is the
second bit of every third packet. A high head there implies an
earlier mark. After a mark, successively longer returning trains
contain arbitrarily late aligned triples of flags. The second bit
of the first flag then heads a tape beginning in 11001100110.

The [Glass](../../forward_loom/glass/README.md) construction is adapted to install
thirty rays simultaneously. At address j = 3k, the head ray is
tap(j+1). A single representative launch with that eleven-bit
prefix forces the western strip and a high tap on the master.
Arbitrary suffixes preserve all thirty bits by Queue periodicity.
Successive selected commands are separated by at least 36 rays.
No source execution is used to prepare the row.

* The pointwise computable stack installs every such contact. Its
  western end has no periodicity guarantee.
* Each finite prefix has the ordinary periodic exterior. A prefix
  through index i suffices for that contact, uniformly over inputs.
  An unlimited trajectory with a fixed periodic exterior remains open.

For elapsed Queue age n, the physical time is Pn and q is
tap(j+1)+Pn. The predicate `Heard` requires a route from time
zero by the preceding raw Queue moves, one further move available,
and a guarded report. The reader can recover the appointments from
the raw moves. It still follows a variable-width parse and counts
commands. Every genuine report implies a prior mark. The theorem
`commandReports` proves the converse, and `paired` supplies
arbitrarily late real contacts and their earlier copies.

The original orbit contains all the contacts. In a diagnostic copy,
flipping q at arrival preserves the full opening cycle and restores
the missing beat. Flipping that same ray at **any earlier tick**
vetoes the guarded report, invalidates every high-head parse at
arrival, and invalidates every ordinary command parse at each later
real command date. An early flip need not preserve the opening cycle.

## Why dropping the route fails

There is a specific counterfeit launch on each sufficiently late ray.
Delete the final zero from the eleven-bit prefix. This gives a
ten-bit tape. At a real command 12i+1 a nonempty tape must have
length 3 modulo 4, so no genuine command can realize this parse at
that address. Yet if the true tape is the eleven-bit prefix followed
by v, the difference of the two launch ages is exactly

```
2^(j+32) * (1+2*body(v)).
```

Consequently the two rows agree on **every** moving site from
tap(j+1)−29 eastwards. Both experiments have the same panel through
the return. The counterfeit even passes a complete Queue parse.
This earlier copy is on the same input and program. The argument
uses periodicity of one clock and holds for any installation meeting
the local hypothesis. It does not require inputs to be phases of a
common master, as in [Queue Boundary](../../../Rule30/CompassQueueBoundary.lean)
and the [finite-memory result](../../general/cook_monitor/README.md). Neither this example
nor those general results excludes a receiver fixed at one physical
location throughout the computation.

## Verification

[Pulse](../../../Rule30/CompassBellApertureSevenSoundPortChorusPulse.lean) ·
[Guard](../../../Rule30/CompassBellApertureSevenSoundPortChorusGuard.lean) ·
[Installation](../../../Rule30/CompassBellApertureSevenSoundPortChorusPatch.lean) ·
[Limit](../../../Rule30/CompassBellApertureSevenSoundPortChorusStack.lean) ·
[Parsing](../../../Rule30/CompassBellApertureSevenSoundPortChorusLocal.lean) ·
[Seeds](../../../Rule30/CompassBellApertureSevenSoundPortChorusCode.lean) ·
[Source](../../../Rule30/CompassBellApertureSevenSoundPortChorusSource.lean) ·
[Intervention](../../../Rule30/CompassBellApertureSevenSoundPortChorusPhysical.lean) ·
[Route](../../../Rule30/CompassBellApertureSevenSoundPortChorusRoute.lean) ·
[False contacts](../../../Rule30/CompassBellApertureSevenSoundPortChorusGhost.lean) ·
[Correspondence](../../../Rule30/CompassBellApertureSevenSoundPortChorus.lean)

Run `python -m research compass_bell_aperture_seven_sound_chorus --steps 16`
for the exact ordinary cone and the launch-age arithmetic. The replay
checks the source and the cone separately. It does not simulate the
enormous intervening Rule 30 orbit. For the one-letter example the
second appointment is a triple and the counterfeit precedes it by
2^71 Queue strobes. The [tests](../../../tests/python/compass_bell_seven_sound/test_compass_bell_aperture_seven_sound_chorus.py)
also check the guard by exhaustive enumeration.
