# A live geometric zero controls two physical outputs

Import `Rule30.TwoFiveZeroMachine`. Names below are in
`Rule30.Two.Feedback.Five`.

`ZeroPort.zero` uses one fixed program and one fixed detector for all
natural inputs n. The sole input is a cleared site at distance
`5521 + 116352 n` in the program's ray coordinates. The rest of the
row is a common template. This position contains a one before
encoding. The template uses the unmarked periodic stock on the right,
a finite program and an alternating left exterior.

The geometric countdown tests its zero and increments a two-bit
operand initially equal to one exactly when the test succeeds.
**The same physical zero wire feeds a five-state device.** With the
identity device, the detector fires once for zero and stays silent
forever for positive inputs. Editing only that wire once reverses
both decisions. `ZeroPort.shared` includes both all-time detector
statements, the arithmetic and the singleton difference.

## How the signal gets out

A moving ray j means cell j+t at tick t, before the common translation
which puts the detector at its fixed site. We can choose any command
index m in the countdown, with `m ≤ n`. Add `129280 m` ticks to every
entry in this table.

| Tick | Moving rays | Physical value |
| --- | --- | --- |
| 24 | 184 and 185 | Unsigned value 1, high bit first |
| 5910 | 184 through 203 | Twenty-cell arithmetic input |
| 5911 | 200 | Zero bit h, true iff m equals n |
| 5919 | 184 | Complement of h |
| 5922 | 184 and 185 | Unsigned value 1+h |

The change from ray 200 to ray 184 in eight ticks follows the extreme
right edge of the observation cone. The 5919 row below ray 184 is
identical to the row from the unmarked stock. This remains true after
editing ray 200 at tick 5911. A triangular inverse therefore installs
the same lower program for both outcomes. No input n or simulated
branch enters that inverse. The proof compares the unmarked template
with a sufficiently distant marker outside the entire cone and uses
the actual countdown for the nearer inputs.

`FromRay.install` is reusable at any observation time and ray. It
preserves the entire high side of the input and sets all lower rays
to a specified controller at the requested time. `FromRay.Good.other`
allows every other data input whose lower rays still agree on that
row. `FromRay.Good.intervene` proves the all-time detector claim for
an edit on the extreme edge of the backward cone.

`ZeroPort.pulse` and `ZeroPort.changed` accept any verified five-state
device. The launch state is 0 when h is true and 4 when h is false.
The edit exchanges these states. `ZeroPort.command` covers every
countdown command up to and including zero on the ordinary orbit,
even if the attached device has already finished.

An arbitrary chosen index m gives a common left program for all
`n ≥ m`. The special case m=0 has no input restriction. This construction
routes one selected decision to a finite program. Additional feedback
would be needed to choose and route further tests on the same orbit.

## Reproduction

```sh
lake build Rule30.TwoFiveZeroMachine
make preload_fast
python3 -m unittest discover -s tests -p 'test_two_five_zero.py'
```

```python
from research.two.five_zero.two_five_zero import program, replay

p = program(0)
for n in [0, 1]:
    print(replay(p, n))
    print(replay(p, n, edit=True))
```

For m=0 the shorter guard checked by the executable puts the zero
wire at cell 13307 and the unique possible alarm at tick 34727.
The program never samples the count during compilation. Replay
follows every row through 23 ticks after the alarm date and optionally
toggles the wire at tick 5911. The Lean theorem uses the uniform guard
and its corresponding date 15103183. The larger raw test skips if
`preload_fast` is absent. The arithmetic cone check always runs.
