# A moving head and a stationary alarm on one Rule 30 orbit

The [Dial Dual](../dual/README.md) strip now runs beside a Canal
receiver. A single fixed 25-cell entrance fits all eight inputs.
**Every moving cell on the original 75-cell path is preserved for
all time.** The first generated head can veto both outputs with
one cell change on a diagnostic copy.

The moving detector reads its first pulse at the first generated
one of the live cyclic tag program. The other detector simply
listens for three consecutive zeros at site zero. Each detector
reports exactly the four cases that eventually empty. Neither
takes a phase input or changes the automaton.

## Construction

Use the [Solo installation](../solo/README.md) and its nine cyclic
appendants on input `!c c 1 b !b 1 !a a`. Let

```
T = 112 × (491025 − 131200a − 16368b − 510(1−c))
d = 41 × (T + 11)
s = d + 25 − T
```

Translate the Solo strip east by s. Its 75 initial cells are then
at s + 1 through s + 75. Use the existing
[Canal boundary fit](../../../Rule30/WatchHeadCanalFit.lean) to prepare only
the western side. At T the phase-two Canal reaches d and the next
25 sites contain `0x1be372a`, low bit first. Immediately after
those sites comes the untouched moving strip.

The western fit uses the first two moving cells at each earlier
tick. It does not need a contact row as an input. Lean derives
the entire contact word from the moving seed, including the four
reset cells at their first visit. The left tail at initialization
is the fixed phase-zero Canal through site zero. The right tail
is zero beyond s + 75.

## Reading the moving strip

T is command 8. The strip contains the generated word
`c 1111 !b 01 !a`, with taps at relative sites 35, 24 and 18.
Both Dual guards recur every 67,108,864 ticks on all inputs,
first at T and T + 86,016 respectively. The raw head at site 35
selects the early guard if c is one and the late guard otherwise.
The chosen first pulse occurs at command 8 or 9.

## Reading site zero

The stationary entrance responds to the full contact at T.
For a = b = 1 it accepts after 100 ticks. For the other two
positive cases it accepts after 178 ticks. Another 129 ticks
produce the standard packet at d − 41, followed by 129 ticks
per remaining station. Negative cases enter the closed lock
by T + 362. The proof covers the entire initial wait and the
infinite silent tails.

| abc | T | First stationary 000 ends | Single-site vetoes checked |
| --- | ---: | ---: | --- |
| 000 | 54,937,680 | Never | |
| 001 | 54,994,800 | Never | |
| 010 | 53,104,464 | Never | |
| 011 | 53,161,584 | 6,911,007,518 | 35 or 24 |
| 100 | 40,243,280 | Never | |
| 101 | 40,300,400 | 5,239,053,598 | 35 |
| 110 | 38,410,064 | 4,993,309,840 | 18 |
| 111 | 38,467,184 | 5,000,735,440 | |

A veto flips one site of a separate copy at T. Relative site i
is then at d + 25 + i. Every listed edit preserves the site-zero
heartbeat indefinitely, including windows crossing the edit.
For 011 and 101, flipping the generated head also shifts the
Dual pulse to the later candidate and silences the moving output
through the pair. The proof tracks the entire moving continuation
of the edited strip.

## Scope

The stationary entrance sees command 8 on all runs. It does not
wait for the second moving pulse. The two outputs share the actual
physical contact. The input-dependent boundary fit and the prepared
date T remain necessary for this construction. Neither detector
handles an arbitrary program or an unknown future launch date.

## Verification

* [First contact word](../../../Rule30/QueueDialDockFilm.lean) and
  [preserved eastern strip](../../../Rule30/QueueDialDockRay.lean)
* [Entrance](../../../Rule30/QueueDialDockGate.lean) and
  [stationary signal](../../../Rule30/QueueDialDockSignal.lean)
* [Live Queue and taps](../../../Rule30/QueueDialDockClock.lean) and
  [one installation](../../../Rule30/QueueDialDockResult.lean)
* [Stationary vetoes](../../../Rule30/QueueDialDockVeto.lean) and
  [joint diagnostic fork](../../../Rule30/QueueDialDockCoupling.lean)
* [Independent replay](queue_dial_dock.py)

```sh
lake build Rule30.QueueDialDockCoupling
python3 -m unittest discover -s tests -p 'test_queue_dial_dock.py'
python3 -m research queue_dial_dock --full 011
```

The native runner checks the entrance, packets, locks and edits
from the contact rows. The optional full mode also evolves the
75-cell moving word from tick zero. The western preparation and
long packet trip are proved in Lean.
