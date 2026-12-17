# One physical appointment for a whole input width

On a restricted family of the eight-rule Track table, the stop and
infinite branches reach the **same physical site on the same tick**.
A generated phase-four head controls the outcome. Five consecutive
zeros at fixed site 73, monitored from tick zero, occur iff the
Track program ever empties. On infinite controls the station stays
on its reference trace forever.

This works for unbounded input widths. The mounting still schedules
one command in advance using the width. The input changes the clock
stride and the finite adapter. The family tests a selected input bit
and does not solve unknown-time admission on general Track programs.

## Which inputs

Use payload `00100` and binary length N = 5·2^h. Length counts binary
letters before [X encoding](../../watch_head_canal/landing/README.md). Number them
from zero. Require zeros at positions 0 and 4·2^h. Write b for the
letter at 2·2^h. Every other letter is unrestricted. All letters have
their own literal copy after the 96 raw appendant bits. At each width,
different accepted words have distinct physical rows.

| b | True tape at k = 40N − 20 | Physical contact | Receiver |
| --- | --- | --- | --- |
| 0 | `10000000` | Low | First five zeros at site 73, then alarm at site zero |
| 1 | `001000000000` followed by X(`00100`) | High | Quiet forever |

Each of the first h sweeps retains the even-indexed letters. One more
produces the three-letter state `0b0` in the other phase, after
40N − 100 raw commands. Another 80 commands give the table above.
For b = 0, the [phase-two warning](../../double_relay_bobbin_track/three/README.md)
writes the X0 record now being sampled, ten commands later. First
exhaustion is exactly 40N. For b = 1 the selector returns to a recurring
nonempty state. The tested command is live on both branches.

## How the dates agree

The tap is rank 3k + 1. Read it 8^k strobes into command k. This is
strictly before the next command on both branches. The age in strobes
at this point is `8^k * (body(tape) + 2)`. The tap toggles every
`2^(3k+1)` strobes and begins low, so it reports the complement of
the head. The first tape has a high head, the second has a low head.

The installer computes a strobe count directly from the original
digits. For a list of bits, `body` reads them as base-eight digits 4
for zero and 6 for one, first digit least significant. Let C0 and C1
be the two constants obtained by adding 2 to the respective tape
bodies in the table.

```text
D(w) = 8^k * (C0 + (C1 − C0)*b) − (body(X(w)) + 1)
```

D is odd. To synchronize a whole width, take a common odd multiple M
of all these durations. The proof uses a product over every binary
word of that width. No forward simulation enters the formula. Keep
the ordinary raw header period P = 2^(96+N) and choose the Queue
stride `P * (M / D(w))`. The odd multiplier preserves every tap
position and header bit. At the common physical tick T = P·M the
selected tap therefore carries b.

For any fixed distance parameter n, [Solo](../../watch_head_canal/solo/README.md)
places this tap at the same J(T,n). The entire half-line strictly
west of J agrees across all inputs **on tick T**. The preparations
before T can differ. Changing just the actual contact value then
reverses the site-zero outcome. The ordinary orbit needs no edits.
The [Welcome](../../watch_head_canal/welcome/README.md) station completes its first
five zeros at `T + 136 + 65*(hops(T,n) − 5) + 47` on every positive.

## Scope and checks

[`commonTime`](../../../Rule30/TrackSyncResult.lean) quantifies first over h and
n and then over every admissible input. [`Good.finish`](../../../Rule30/TrackSyncWindow.lean)
proves exact first exhaustion. [`earlier`](../../../Rule30/TrackSyncBoard.lean)
retains every command of the external Queue reader, and
[`recover`](../../../Rule30/TrackSyncEdges.lean) proves input recovery at a
given width. [`Good.intervention`](../../../Rule30/TrackSyncGate.lean) gives the
one-cell diagnostic. The same period-137 west tail and blank east
tail work throughout.

The encoder uses the distinguished original bit b in the stride
formula. This bit already determines the answer on this restricted
family. The construction does not turn a computation of unknown
duration into an autonomous appointment. It does show that a stationary
receiver can use one genuine contact time and place for both outcomes
at unbounded command indices.

```sh
lake build Rule30.TrackSyncResult
make orbit_fast
python -m research track_sync
python -m unittest discover -s tests -p test_track_sync.py
```

The script replays raw Track commands and checks the calendar with
exact integers. Even at N = 5, T has 20,236 binary digits. A separate
small Rule 30 experiment uses the two-cell clock and a two-bit tape
with no append on the first command. The first bit chooses a delay
of 9 or 11 strobes, the complementary stride gives physical tick 99,
and the second bit controls the receiver. This small experiment runs
through the site-zero alarm or the corresponding control horizon.
The full-width Track result is verified by the Lean proofs.
