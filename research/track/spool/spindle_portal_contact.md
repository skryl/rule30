# A generated selector tests a previous write

The [Cadence register](spindle_portal_cadence.md) established repeated
use of a generated bit, including a diagnostic change at an earlier
write. This experiment uses two independent input sites on an otherwise
fixed initial row. **No cell is changed during either run.** One input
selects when a real pulse train terminates. The other loads a storage
bit which has already been written and read again when the train ends.

```sh
python -m research.track.spool.spindle_portal_contact --rank 2 --visits 2
```

For this layout, sites −7 through 8263 hold the initial patch. All
other sites are zero. Site 8263 is the selector a. Data bit b selects
whether to complement site −6 of the common preparation. The same
8,271-site patch works for all four assignments. The AVX512 replay
gives the following actual cells.

| a | b | Earlier reads and writes | Stored | Emitted | Prior | Output |
| --: | --: | --- | --: | --: | --: | --: |
| 0 | 0 | 0→1, 1→0 | 0 | 1 | 1 | 0 |
| 0 | 1 | 1→0, 0→1 | 1 | 1 | 1 | 0 |
| 1 | 0 | 0→1, 1→0 | 0 | 0 | 1 | 1 |
| 1 | 1 | 1→0, 0→1 | 1 | 0 | 1 | 0 |

The raw result at tick **5858**, site **5851**, is a AND NOT b in
this example. The sign is generated at tick 5855. The earlier rank
visits begin at ticks 5734 and 5794. The last rank read is at 5854.
The previous rank write is physically present at that read.

## How it scales

Take a rank i ≥ 0 and V ≥ 1 earlier visits. Write n = 2^i V.
In the [Restart](spindle_portal.md) syntax the program is
`1?+` followed by n−1 copies of `1`. It charges a counter from a,
tests the result, then adds one and charges the high marker n−1
times. The new count is n+a. It issues that many 15-tick blocks.
At launch n a low selector has reached the terminal trit and a high
selector still has a regular block. The two cells on the western
side of the pulse port return to 11 every block. Their next update
produces a physical bit p = NOT a.

Use ray z to mean site z+t at tick t. The receiver occupies rays
−2 and −1. The rank lies at −2−D, for i < D < 30·2^i. Its address
is determined once by the infinite repeating reference for the
receiver, independently of both inputs. The first distances are 2,
3, 4, 6, 7, 14 and 15. A carry returns to rank i every 15·2^i
ticks. On these visits it displays b XOR the visit parity, starting
with visit 0. Its crossing writes the opposite bit which appears
at the following visit. There can be many shorter scans in between.

At the final visit T = 1774+510n, the old digit s is b XOR the
parity of V. Set d = floor(D/2). A pulse moves west at unit speed
through the cleared interval to the rank. At T+d+2 the target at
ray −2d−3 has changed from its immediately prior value by XOR with

```text
(D is even AND s) OR (p XOR parity(d)).
```

The target is the addressed ray for odd D and its western neighbor
for even D. The two runs have *identical* registers at launch T,
and the target at T+d+1 is still identical, even when changing b
has altered the preparation. Thus a change of selector changes the
output exactly when D is odd or the stored bit is zero. In particular
every even-distance rank has a nonlinear two-input result. The
exact polarity depends on the layout. The example truth table above
is a replay. The gate equation and sensitivity test hold generally
in Lean.

There are 2563+713n+D explicit positions, including a selector at
2559+713n and a data pin at −2−D. The receiver geometry takes one
input-independent reference run at 15·2^i ticks. The script and
its inverse histories can be prepared with quadratic bit work in
n. Changing inputs costs only the two literal assignments. Time
and width are linear in n, exponential in the rank at fixed V.

## Proof and limits

* [Contact](../../../Rule30/TrackSpoolSpindlePortalContact.lean)
  and [Drive](../../../Rule30/TrackSpoolSpindlePortalContactDrive.lean)
  give the return and the repeated vs terminating drive.
* [Source](../../../Rule30/TrackSpoolSpindlePortalContactSource.lean),
  [Board](../../../Rule30/TrackSpoolSpindlePortalContactBoard.lean)
  and [Load](../../../Rule30/TrackSpoolSpindlePortalContactLoad.lean)
  cover the program, the two independent pins and the free suffix.
* [Write](../../../Rule30/TrackSpoolSpindlePortalContactWrite.lean)
  and [Reread](../../../Rule30/TrackSpoolSpindlePortalContactReread.lean)
  cover launches and reuse of the previous crossing.
* [Plane](../../../Rule30/TrackSpoolSpindlePortalContactPlane.lean)
  and [Separate](../../../Rule30/TrackSpoolSpindlePortalContactSeparate.lean)
  prove equality of the lower histories at the shared launch and
  the exact test for a changed output.
* [Program](../../../Rule30/TrackSpoolSpindlePortalContactProgram.lean)
  and [Gate](../../../Rule30/TrackSpoolSpindlePortalContactGate.lean)
  combine the finite layout, dates, all earlier writes and the
  final branch. The clocked data read occurs on a moving ray.

This is an arbitrarily long but bounded program. The earlier
storage visits are genuine operations on one orbit. There is one
terminal selector change. A later train launched by this output,
a general tag update, and an intrinsic stationary halt detector
remain open for this device.
