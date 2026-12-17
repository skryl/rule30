# Twist, two raw commands control one physical launch

[Twist.coupled](../../../Rule30/PentaTwistSignal.lean) gives an automatic
stationary alarm for the two-rule program `(10,0)` on two independent
input digits and two arbitrary binary words. The alarm is the
13-site marker `0010101101010` at sites −12 through 0, watched
every tick.

Two independent digits change the positions of three generated highs.
The sixth generated digit is their exclusive-or. A Rule 30 cell
produces this digit from its neighbors in one tick. A high releases
a pulse into the comparison, and a low leaves the whole array quiet.
The alarm appears iff **the two inputs differ and u has fewer ones
than v**. This is exactly when the cyclic tag tape empties.

Setting that generated cell to either value makes the alarm agree
with the corresponding logical intervention **at the actual generated
head**, with the phase and entire pending suffix held fixed.
The ordinary run has no edits, external timing inputs or moving reader.

## Two inputs and a variable-length write

Number commands and generated digits from zero. Use the twelve source
commands `0 x 0 (!y) 1 1 1 0 1 0 0 0`. Each of x and y appears once.
Each of commands 1 and 3 appends either one zero or nothing. The
remaining commands append `1001010`. Thus the length of the leading
run of zeroes is x+1−y. Digit 5 differs because the same three
highs land at different positions.

| x | y | Appended by the first 12 commands | Digit 5 | Alarm condition |
| --- | --- | --- | --- | --- |
| 0 | 0 | `01001010` | 0 | Never |
| 0 | 1 | `1001010` | 1 | count(u) < count(v) |
| 1 | 0 | `001001010` | 1 | count(u) < count(v) |
| 1 | 1 | `01001010` | 0 | Never |

The fields follow these twelve commands. With n = |u| form l from
four ones followed by twelve copies of (u with n+1 trailing ones).
Form r from twelve copies of (v with n+1 trailing ones). Encode each
bit as in [Slant](../slant/README.md), using `1100` for each left one,
`0110` for each right one and `0000` for each zero. If w is the
initial source word, digit 5 reaches the head at |w|+5, at phase one.

Write A = count(u)+n+1 and B = count(v)+n+1. The field counts
are 12A+4 and 12B. The proof treats the generated head d as a
free digit, including both possible single-site interventions.

* For d = 1 with x ≠ y, one sweep reduces to Slant's high-start
  band test on 6A+3 and 6B. With x = y an inserted high instead
  gives a band test on 3A+1 and 3B. In each case the upper band
  bound holds by padding, and the computation drains iff A < B.
* For d = 0, both the unchanged low and the erased high reduce
  to [Lever's residue test](../lever/README.md) on 6A+2 and 6B.
  The test guarantees an infinite loop.

[Cases](../../../Rule30/PentaTwistCases.lean) proves these reductions.
[Source](../../../Rule30/PentaTwistSource.lean) traces them back to the
actual appends. [Head](../../../Rule30/PentaTwistHead.lean) identifies
the command and the whole remaining tape after the preceding
five generated digits have been consumed.

## One physical cell

Use N = 3+|l|+|r|. The physical payload is ⌈N/200⌉ zeroes,
l, then the complement of r. Put M equal to its length, k = |r|,
J = 90+1140M. Below J use [Balance](../../hidden_tile/balance/README.md)
with these packets and threshold k. At J write the following
116-cell plate, least-significant bit first, then continue the
period-26 tile. The two masks are disjoint.

```text
base   0x71b9e2118c3884f7b294351ca53f4
x mask 0x180000000000000000000
y mask 0xadc00000000000000000000
```

Apply only the x mask for x = 1 and only the y mask for y = 1,
with both applied when both inputs are high. This asks no joint
question of x and y at installation. The complete [finite patch](../../../Rule30/PentaTwistCode.lean)
has 486+29700M+5304k sites between periods 2 and 26.

The twelve raw commands occupy distinct offsets from J at tick zero.

```text
74 80 75 83 71 72 73 76 78 77 81 85
```

Sites J+80,81,82 carry x,0,y respectively. Rule 30 produces x XOR y
at site **J+81 at tick 1**. Changing x changes two initial sites,
J+79 and J+80. One tick later the two entire rows differ only at
the generated cell. This proves that setting the single cell gives
the full physical future of one of the two choices of x at fixed y.

The [generated packet](../../../Rule30/PentaTwistDisplay.lean) also appears
at a common tick and at a single fixed site for all four settings.
Pad the 7–9 generated bits out to nine with zeroes, then append the
two validity bits for indices 7 and 8. The following columns give
two separate ways to read those eleven cells in order.

| Observation | Positions or dates |
| --- | --- |
| Tick 29, offsets from J+29 | 70,69,66,75,71,72,79,73,82,74,77 |
| Site J+98, ordinary ticks | 20,29,39,40,46,65,66,72,73,74,76 |

The latter site is fixed throughout each run and common across equal
lengths. Its absolute position depends on the lengths. The actual
alarm always stays at −12 through 0.

At tick 68 [the launcher](../../../Rule30/PentaTwistPlate.lean) has either
entered the same certified pulse state on both high branches or
kept the undisturbed period-17 clock on both low branches.
[Socket.Sends](../../../Rule30/PentaTwistSocket.lean) is the reusable
interface. It only asks for the low pair up to launch and a pulse
certificate at 68, or the low pair forever. The [alarm theorem](../../../Rule30/PentaTwistAlarm.lean)
applies to any such sender. With h high payload bits and an enabled
pulse, h < k gives first hit 1224+7140M+1326h. In all remaining
cases the detector [stays silent forever](../../../Rule30/PentaTwistQuiet.lean).

[Twist.echo](../../../Rule30/PentaTwistPin.lean) rereads digit 5 on the
eastbound ray J+80 every 17 ticks beginning at tick 1.
[Twist.west and Twist.east](../../../Rule30/PentaTwistSlots.lean) give
[Lever](../lever/README.md) contacts for every other data frame,
numbered from 3. Their input and write observations finish before
tick 34N+1, another echo of digit 5. Every data-frame return
follows that tick. The [first missing clock beat](../../../Rule30/PentaTwistRead.lean)
at each return occurs only on the enabled branches.

## Scope and replay

The extra observation times verify the displayed data. The alarm
needs none of them. The single-site intervention acts at the write.
The edited physical trajectory agrees with the edited tag computation
on its verdict. It can display a different earlier prefix after the
intervention. The unbounded comparison physically crosses a prepared
array, and the later generated sweeps are reduced algebraically. A
general recurrent FIFO and Rule 30 universality remain open.

```sh
lake build Rule30.PentaTwistCode
make hidden_tile_pin orbit_fast
python -m research penta_twist 0 1 0 1
python -m unittest discover -s tests -p test_penta_twist.py -v
```

For x = 0, y = 1, u = `0`, v = `1`, command 321 is the generated
head. Its physical write is at tick 1, site 87951. The first alarm
occurs at tick 588132. Replacing that cell by zero yields no hit
through the checked cutoff 597584. For u empty and v = `1`, all
four control assignments have the same site 46911 and command 177.
The enabled settings give first alarm 315180, the other two give
no alarm, and every single-site diagnostic reverses that verdict.
