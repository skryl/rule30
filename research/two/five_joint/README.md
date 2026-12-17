# A conditional subtraction with a stationary joint-zero alarm

Import `Rule30.TwoFiveJointMachine`. The main statements are in
`Rule30.Two.Feedback.Five.Joint`.

For arbitrary naturals A and n, **`joint_zero`** gives a fixed detector
that fires once if both inputs are zero and stays silent forever
otherwise. The input A uses k+1 base-four digits and n is one cleared
site in a periodic right tail. For fixed A and k the same row apart
from this marker works for all n. The lower program is prepared using
the unmarked template, which includes A.

The more general **`shared`** selects any command m with m ≤ n.
The geometric test h = [m = n] physically subtracts h from A.
The borrow q = h [A = 0] enters the five-state machine.
The fixed detector fires at `date k m` if q is one, and never otherwise.
Flipping precisely the geometric test cell on its actual row
replaces h by 1−h in both the arithmetic and the alarm, with the
same higher digits and continuation.

## Where to read the bits

Use the moving coordinates of `front`. At tick t ray j is the physical
cell j+t+`distance k m d`. Set

* S = 4^⌊(18+16k)/3⌋ 2^((18+16k) mod 3)
* T = 129280 S m
* M = 4^(k+1).

The cleared initial site has ray coordinate 5521 + 116352 S n.

| Tick relative to T | Moving rays | Value |
|---|---|---|
| 24 | 184, 185 | Signed transfer operand 1 |
| 5911 | 200 | Geometric test h |
| 5922 | 184, 185 | Transfer operand 1−h |
| 5922 | 182, 183 | Complemented low digit after subtraction |
| 5930+8i | 166−16i | Borrow after i+1 digits, 0 ≤ i ≤ k |
| 5930+8k | 166−16k | Final borrow q |

`arithmetic` proves A′ + h = A + M q on the live digits and identifies
the output ray. It applies at every ordinary opening through the zero
command, even after the selected readout. `pulse` supports any verified
five-state continuation. The alarm specialization uses commands
498265 and 140453. They map the no-borrow packet 0 to 2 and the
borrow packet 4 to 0. The five-state stationary detector then tests
for packet 0. The uniform alarm date is
13 · 2049 · (⌈(T+5930+8k)/13⌉ + 113) + 4.

`Collision.swap` proves the physical intervention using all 8192
choices of a six-bit left flank, one input bit and a six-bit right
flank. On tick T+5922 the entire row below ray 186 agrees with the
opposite decision. This includes the two-bit signed operand, the
neighboring digit and the whole continuation. `changed_arithmetic`
propagates that equality through the rest of the subtraction.
`alternative` proves the all-time detector statement after the edit.

The arithmetic path is unbounded in width and in the number of
geometric openings. One selected opening feeds a finite device. No
further countdown is initialized by the output in this construction.

## Reproduction

```sh
lake build Rule30.TwoFiveJointMachine
make preload_fast
python3 -m unittest discover -s tests -p 'test_two_five_joint.py'
```

```python
from research.two.five_joint.two_five_joint import program, replay

p = program(0, k=3)
for n in (0, 10**20):
    print(replay(p, n))
    print(replay(p, n, edit=True))
```

Python replays m=0 with a shorter checked detector guard. It only
materializes the relevant input interval, even for a distant marker.
For k=3 the test is at site 13437 and the possible alarm at tick
34987. A=0 and n=0 produces the four successive borrows (1,1,1,1),
closing A′=255, packets (4,0) and that alarm. A=16 and n=0 produces
(1,1,0,0), A′=15, packets (0,2) and no alarm. The replay checks all
rows through 23 ticks after the date. Lean gives the all-time result
with the uniform date 15209731. Only the full cone test requires
`preload_fast`.
