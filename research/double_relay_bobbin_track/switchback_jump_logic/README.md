# Two generated heads drive successive instructions

Two copies of [Penta Logic](../../penta/logic/README.md) run in one row.
Each writes a singleton and reads it at tick **1,312**.
A repeating three-instruction [Jump](../switchback_jump/README.md)
controller takes the first result, chooses a later instruction and
samples its operand. In the four ordinary trials the later operand
is exactly the second generated head. Flipping only that head
reverses the operand and the branch on **all four** inputs.

There are two levels of evidence.

* Lean proves both six-command source histories, their generated
  singletons, first delivery and first intervention. It proves all
  subsequent decisions and marker gaps in terms of the raw value
  admitted at each visit. It also proves common periodic exteriors
  and that the only variable sites in the two-copy example are
  initial sites **25 and 9,296**.
* Direct Rule 30 evolution checks that the second value equals the
  second generated head at the chosen displacement, and that changing
  that head changes the value. The equality at this particular later
  contact is a computational result. No general transport rule from
  the second source has been proved.

## Two independently writable sources

Let b and c be the two variable sites. Each source uses mode zero,
first operand zero, and an independent second operand. Its initial
tag tape is therefore `0b1` or `0c1`. The cyclic table is
`0, 0, 1, 01, 0, 000001`.

* With input `001`, command 3 writes `01`. The singleton at command
  5 comes from its second position and is one.
* With input `011`, command 4 writes `0`. Command 5 sees that zero.

The generated heads are therefore !b at site 1,329 and !c at site
10,600, both at tick 1,312. The source displacement is 9,271.
The first singleton travels through [Tidepool](../../flare/tidepool/README.md).
At tick 6,872 the gate reads the inverse b at site 6. If b is zero
the controller selects COPY at site −16 at tick 52,720. If b is one
it skips that instruction and selects NOT at site 6 at tick 98,612.
The controller already contains these choices. It is never reloaded.

The two instructions compute b XOR the later admission. In the
ordinary trials this is XNOR of b and c. The physical result chooses
between the western and eastern pins for the following visit.

| b | c | Later value | Result | First two marks at −1,102 | Following visit |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 41,855 and 101,295 | 144,482 at 6 |
| 0 | 1 | 0 | 0 | 41,855 and 87,725 | 98,590 at −16 |
| 1 | 0 | 1 | 0 | 55,425 and 133,595 | 144,460 at −16 |
| 1 | 1 | 0 | 1 | 55,425 and 147,165 | 190,352 at 6 |

Arm the one-column Jump test at tick 6,872. Its first two consecutive
matches give the spacing codes 59,440, 45,870, 78,170 and 91,740
respectively. These codes distinguish both the first and the second
decisions. The first decision alone detects whether the first source
empties. All future visits use the same rolling sensor.

For the second-head intervention, toggle only (1,312, 10,600).
The first selected command and its date are unchanged. All four
later values and all four outcomes reverse. For the first-head
intervention, toggle (1,312, 1,329). The first command choice and
date reverse in all cases, with or without the second toggle. In
this situation the second head need not control the new route.
For example, with b=0 and the first toggle, the later value is one
in all four combinations of c and the second toggle. The tested
channel is conditional on the ordinary first delivery.

## General interface and bounds

[JumpTide](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpTide.lean)
accepts any one Tidepool opening and any Jump program. Whenever
the remote edit satisfies Tidepool's recovery condition,
[JumpTideFlip](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpTideFlip.lean)
sends the sample from the altered run to the same unmodified western
controller. For the full single-source XOR/NAND example,
[JumpLogic](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpLogic.lean)
uses program sites 19 and 20 and single operand sites 26 and 25.

[JumpScene](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpScene.lean)
restricts the physical source requirements to initial sites 17 through
2,650. [JumpTwin](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpTwin.lean)
allows any second displacement at least 6,871. This keeps the two
sets of readings separate and protects the first delivery, including
under both edits. The second-contact equality in the table above is
specific to the searched displacement 9,271 and the repeating Jump
program `12,12,3`.

[JumpTwinGate](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpTwinGate.lean)
proves the exact initial pins and common tail. The west has transient
plus period bounded by `2^(2 (6872 + 32874 + 45870·3)) + 219`.
The initial east is zero after site 9,300. The executable derives
the finite western suffix needed for each exact light cone.

```sh
lake build Rule30.DoubleRelayBobbinTrackSwitchbackJumpTwinGate
make preload_fast orbit_fast
python3 -m research double_relay_bobbin_track_switchback_jump_logic
python3 -m research double_relay_bobbin_track_switchback_jump_logic --flip-second
TRACK_JUMP_FULL=1 python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_switchback_jump_logic.py
```

The full tests check 16 single-source trials and 16 two-source trials.
They replay both moving observers, all gate labels and complete
stationary marker windows. The ordinary two-source runs use neither
edits nor an externally supplied second operand. The moving observers
still use external arithmetic to verify the source interpretation.
The controller needs none of that arithmetic to run. This construction
has two finite writers and bounded gaps. It does not establish an
unbounded physical command queue.
