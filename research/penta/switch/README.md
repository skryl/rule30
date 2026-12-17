# A generated head switches the later command schedule

[Switch.causal](../../../Rule30/PentaSwitchAlarm.lean) follows two successive
generated heads into one stationary Rule 30 alarm. Changing only
the first head changes which later command creates the report,
when that command runs and, in one program mode, the value of
its generated singleton. A one-cell change of program selects
whether the first head can affect the singleton.
Changing only the singleton afterward reverses the verdict again.

The ordinary installation contains one mode pin at 227202 and
three copies of one data pin at 227203, 227208 and 227210. Use
negative polarity, setting the mode pin to !p and all three data
pins to !b. [Switch.pins](../../../Rule30/PentaSwitchWall.lean)
proves that every other initial site is fixed. Start at tick zero
and watch consecutive readings of site 2 for the first 00. The
alarm occurs exactly when the source tape empties. This computes NOR on logical p and b,
or AND on the two raw pin values. In ordinary
operation there are no interventions and no external control of
the orbit.

## The two generations

The initial word is `(!b,b)`. Append only on a high head.

| Command index | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Appendant | 01 | 11 | 0 | 1 | p | 000001 |

The first two commands leave the generated pair `(b,1)`. At tick
187 the head is at site 227394. Optionally flip that one cell,
keeping its companion untouched. Write q for the resulting head.
[Switch.switch](../../../Rule30/PentaSwitchSource.lean) proves that this
source intervention gives the full state reached by running the
other input for two commands when the flip is made.

| q | After command 2 | After command 3 | Source of the singleton at command 5 |
| --- | --- | --- | --- |
| 0 | 1 | 1 | Command 4 emits p |
| 1 | 10 | 01 | Command 3 emits 1 |

Command 5 sees the singleton p OR q. With a low singleton
it empties the tape. With a high singleton the entire source state
at command 5 returns after six more commands.

## What changes in the moving clock

The [Needle reader](../needle/README.md) reads the program bit at tick
zero and receives the initial length two. It sees actual bits at tick `43 + 2t` on six
rays starting at 227201 plus offsets 9, 8, 6, 5, 3, 0. Each ray
advances one site per tick. The following physical dates are the
commands and the masks used to schedule future commands.

| q | Command 2 | Command 3 | Command 4 | Rank-five write mask | Command 5 |
| --- | --- | --- | --- | --- | --- |
| 0 | 187 | 251 | 587 | 1195 | 1323 |
| 1 | 187 | 443 | 1067 | 939 | 1323 |

Both rows reach the same final singleton site 228524 at tick 1323.
[Switch.generation](../../../Rule30/PentaSwitchAlarm.lean) identifies the
producer, its mask and its output bit. Each mask is sampled after
its command and before the next command.

The reset works beyond these individual appointments.
[Switch.aligned](../../../Rule30/PentaSwitchRanks.lean) proves that from
strobe 72 onward, all four affected ranks at every aligned strobe
agree with the ordinary input q. This includes the branch with
the original input opposite to q. Six complementation periods
survive on both sides of the intervention. The proof uses a
reference row to describe the new phases. The observer has no
access to that reference, the input bit or a flag for the flip.
[Switch.trajectory](../../../Rule30/PentaSwitchSplice.lean) proves that the
same observer, fed just the actual film, follows the switched
source through command 5, including all changed appointments.

## The stationary check

The common Tidepool aperture is at site 227190 at tick 7090.
The stationary alarm is the first consecutive 00 and first missing
high of an 11-tick reference cycle at site 2, ending at tick 461467.
A quiet run follows the reference cycle forever.

| Mode p | Input b | Ordinary | First flip only | Final flip only | Both |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | alarm | quiet | quiet | alarm |
| 0 | 1 | quiet | alarm | alarm | quiet |
| 1 | 0 | quiet | quiet | alarm | alarm |
| 1 | 1 | quiet | quiet | alarm | alarm |

[Switch.control](../../../Rule30/PentaSwitchAlarm.lean) proves that the first
flip affects both the singleton and the aperture exactly in mode 0.
In mode 1 the schedule and producer still change. A final flip
always changes the stationary decision.

[Link.extend](../../../Rule30/FlareTidepoolRestart.lean) is reusable.
It carries the full stationary movie through any finite sequence
of optional physical edits satisfying the Tidepool recovery
conditions. Each edit must allow an aligned reset before the next
edit and the selected opening. The eastern light cone is retained
and the required western wall is restored. All older frames remain
unchanged. [Link.record](../../../Rule30/FlareTidepoolFilm.lean) applies the
same first-miss theorem after such a sequence.

The control experiment covers a finite source family. Its moving
clock is an external interpretation. The rank-five mask already
has the final value, and no assertion of unique mediation through
either head is needed. The two single-site interventions distinguish
influence on later physical readings from a bare agreement of truth
tables. The receiver uses a selected aperture, so the result gives
no indefinitely armed receiver for arbitrary tag programs.

## Replay

Run `python -m research penta_switch` to regenerate the moving observations
and all sixteen aperture values. With the native `orbit_fast` runner,
`python -m research penta_switch --full` also scans site 2 at every tick
through the common deadline. Lean proves the infinite quiet cases.
