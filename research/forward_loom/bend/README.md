# Two stationary reads write west and return

The program runs on one ordinary Rule 30 trajectory. A pulse
approaches a change of medium. Site 0 sends one bit four sites to
the west. The bit comes back to site 0, while the writing site now
holds its complement. That site immediately performs a second
write and return.

Watch **0000010 at sites −93 through −87, a low at −65 and a high
at −4**. This fixed nine-cell test runs every tick. The high at −4
is the second return. A single initial switch turns the alarm on or
off. The quiet input keeps both rounds of activity.

## Read, write, read again

Choose n ≥ 0 and let T = 68(n+2)+9. The switch b is at site
10(n+2)+2. Sites and times in the table are ordinary coordinates.

| Tick | Operation | Site | Switch 0 | Switch 1 |
|---|---|---:|---:|---:|
| T | First read | 0 | 1 | 0 |
| T+6 | Western write | −4 | 1 | 0 |
| T+10 | First return | 0 | 1 | 0 |
| T+10 | Second read | −4 | 0 | 1 |
| T+16 | Western write | −8 | 0 | 1 |
| T+20 | Second return | −4 | 0 | 1 |

[Bend.report and Bend.stages](../../../Rule30/ForwardLoomBendCode.lean)
prove this for every length. On switch 1 the first hit is exactly
**T+20**. On switch 0 the detector stays quiet forever. For n = 3
the reads start at 349 and the positive report occurs at 369. The
seven clock bits already match at 284. The bit at −65 rejects
that early match. The alarm uses no read counter or supplied date.

The [transfer](../../../Rule30/ForwardLoomBendRelay.lean) also works on
two live phases of the incoming pulse. The infinite silence result
uses the off switch. It does not assert silence on every pulse
with a one payload.

## What causes the report

Each row of the next table describes a separate diagnostic run.
Set a single cell to v after sampling the indicated tick, then
continue with Rule 30. The ordinary construction never makes
these edits.

| Cell replaced | Time | Result |
|---|---|---|
| 0 | T | Both rounds run with v and then its complement. The alarm at T+20 reads the complement. |
| −4 | T+6 | Site 0 at T+10 reads v. |
| −4 | T+10 | The second round runs with v. The alarm at T+20 reads v. |
| −8 | T+16 | The alarm at T+20 reads v. |

[Bend.read, rewrite and load](../../../Rule30/ForwardLoomBendControls.lean)
keep the other eight detector cells fixed at the readback. They
make no claim about later alarms after an edit. In each round the
outward trip needs six ticks for four sites. The last four ticks
return the bit at the speed of the Rule 30 light cone.

## Installation and proof

The eastern material is the [26-site carrier](../../hidden_tile/overview/README.md).
Its clock repeats after seventeen ticks in the frame moving one
site east per tick. A [seven-cell join](../../../Rule30/ForwardLoomBend.lean)
bridges that carrier to a different 85-site medium with the same
frame period. The row from west to east consists of

* copies of the 85 bits of 0xc80a1febc9196dc314f83, low bit first
* 1011110 at sites −T−7 through −T−1
* 3(n+2) copies of tile 0 beginning at −T
* copies of tile 0 forever, with just bit 11 of the first such
  copy set to the switch.

At T the input to the two rounds occupies sites −24 through 3
plus a conditional high at 4. The [cell proof](../../../Rule30/ForwardLoomBendCell.lean)
checks both possible reads and all 128 eastern extensions of the
first contact compatible with the conditional high. At T+10 sites
−14 through 0 are then exactly 0x358a or 0x618a, low bit first.
That 15-bit interval is the next interface. All 64 choices of its
six eastern neighbors work for the second round.

The [clock proof](../../../Rule30/ForwardLoomBendAnchor.lean) checks the
seven-site pattern across the moving join and the periodic
exteriors. The [trajectory proof](../../../Rule30/ForwardLoomBendLight.lean)
shows why the active pulse cannot contaminate those samples
before the intended date. The [alarm proof](../../../Rule30/ForwardLoomBendAlarm.lean)
combines the early exclusion and permanent quiet branch with the
actual generated bit.

## Remaining problem

The carrier length can be arbitrarily large. The two rounds
after contact have fixed depth, and the launch switch is present
at initialization. An autonomous queue still needs to accept
additional items, preserve all unread ones and repeat this
operation without a preset number of turns. No general cyclic tag
halt test follows here.

~~~sh
lake build Rule30.ForwardLoomBendCode
make orbit_fast
python3 -m research forward_loom_bend 3 --controls --scalar
python3 -m research forward_loom_bend 40 --controls
python3 -m unittest discover -s tests -p test_forward_loom_bend.py
~~~
