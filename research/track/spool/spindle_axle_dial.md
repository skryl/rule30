# In-place writes under a generated eight-phase controller

The [first Boolean bank](spindle_axle_bank.md) carried independent operands
and a writable control bit on a separate guard. This version uses the **same
moving coordinate** for an operand, its conditional update and a later
control. A single change to that computed bit changes all subsequent
operations exactly as changing the corresponding operand would. The chosen
bit remains readable on every return, with no further intervention.

[Dial.Fixed.start](../../../Rule30/TrackSpoolSpindleAxleDialFixed.lean)
combines this tape with the concrete eight-rule source, its complete first
command projection, the generated high-letter test and the site-zero detector.
Each supplied list of operations is finite. The return theorem restores the
same selected program state at each visit. Passing a newly computed queue
and controller into the next eight-phase command without reloading a board
is still open.

## A one-cell control for three states

Work in the right-moving frame. Coordinate `j` at time `t` denotes ordinary
site `j+t`. An incoming trit `q` enters a 362-site command from the east and
exits at its western edge after 240 ticks. A data bit `d` chooses the initial
command stock. Both stock pairs work for arbitrary incoming trits and all
the permitted western tape seams.

| Pair | Incoming q | Output for d = 0 | Output for d = 1 | Raw computed control |
|---|---|---|---|---|
| Direct | 0 | 0 | 1 | d |
| Direct | 1 | 2 | 2 | d |
| Direct | 2 | 1 | 0 | d |
| Update | 0 | 1 | 0 | d |
| Update | 1 | 2 | 2 | d |
| Update | 2 | 0 | 1 | NOT d |

In the direct pair the raw control is at offset 113 at age 172. The
updated pair holds the literal at offset 113 initially and again at age
168. At age 173 that coordinate holds `d XOR (q == 2)`. Flipping the
single control cell now delivers the opposite column of the table while
preserving the entire unconsumed tape. For q = 1 both columns agree.
Only one flip is required in the intervention experiment. Ordinary
execution needs none.

The stock words came from a bit-parallel AVX-512 search over command
sequences and intervention sites. [DialCertificate](../../../Rule30/TrackSpoolSpindleAxleDialCertificate.lean)
independently checks their first 168 ticks, intervening updates and exact
continuations in Lean. [DialGate](../../../Rule30/TrackSpoolSpindleAxleDialGate.lean)
and [DialTape](../../../Rule30/TrackSpoolSpindleAxleDialTape.lean) extend the
finite certificates to arbitrary eastern data and arbitrary compatible
programs west of the command.

## One record

The updated pair implements all [16 truth tables](spindle_axle_bank.md#the-16-operations).
A program record with incoming register `b` computes `b ← f(b,d)`.

```text
                3 trit operations             4 trit operations
register b ────────────────────────► q ─┐  ┌─────────────────────► register f(b,d)
                                         │  │
original data d ───► d ──► d XOR (q=2) ──┴──┘
   tick 0           816        821                                    1752
```

The record starts at ray `j`, spans 2644 sites and enters the next record
at `j−2644`. The operation chooses the first three and last four trit
instructions. The data field starts at `j−1340` and occupies 362 sites.
The literal and its computed control are on ray `j−1227`. Replacing the
initial data stock can change multiple sites in that field. All other
sites of the initial row stay identical.

For **every** invocation where reversing `d` changes the answer, the
computed control is literally the new register value. For example XOR
chooses trit 0 on an incoming zero and trit 2 on an incoming one. The
register is written back into the operand ray and reread by the next
operations. On an invocation that ignores its operand, a change can
leave the later register untouched. [DialCode](../../../Rule30/TrackSpoolSpindleAxleDialCode.lean)
checks the truth tables and the exact sensitivity condition.
[DialRun](../../../Rule30/TrackSpoolSpindleAxleDialRun.lean) proves the
physical write and subsequent use for arbitrary instruction lists.

## Repeated reads and the stationary result

[DialMemory](../../../Rule30/TrackSpoolSpindleAxleDialMemory.lean) gives a
stronger test than comparing the last bit. From the time of a one-cell
intervention, the two trajectories differ on that moving ray **at every
tick**, and all rays to its east agree. Every repeated suffix contains
the expected new control bits, register sequence and terminal answer.
The common period used in the proof is `2^(L+max(0,−J))`, where `L` is
the eastern blank bound and `J` is the final record boundary after exit.
It can be extremely large. The two trajectories retain different writes
under repeated visits. Neither theorem creates a new operand list on a
subsequent visit.

[DialLayout](../../../Rule30/TrackSpoolSpindleAxleDialLayout.lean) proves
the independent initial fields and recurrence on the capped row.
[DialAlarm](../../../Rule30/TrackSpoolSpindleAxleDialAlarm.lean) and
[DialSource](../../../Rule30/TrackSpoolSpindleAxleDialSource.lean) connect
the result to the vertical pattern `0100` at site zero. They also handle
a first-pass intervention at either the original generated source bit
or an arbitrary later in-place write.
[DialProgram](../../../Rule30/TrackSpoolSpindleAxleDialProgram.lean)
combines these claims with the original eight-phase snapshots.

## Replay

Build the accelerated orbit runner and run the following from the repository root.

```sh
python -m research.track.spool.spindle_axle_dial 00100 101 61 60 61
python -m research.track.spool.spindle_axle_dial 00100 101 61 60 61 --change 0
python -m research.track.spool.spindle_axle_dial 00100 1 60 --detector
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial
```

The first run generates one and XORs it with `101`. The register sequence
is `1001`. The second run changes the first computed bit, producing `1110`.
The initial operand and the stored operand at age 816 are `101` in both.
Samples at age 821 are collected immediately before any edit at that tick.
The later two writes change from `01` to `10`, even though their
original operands remain identical. Use `--change -1` for a source edit.

The one-record example reaches `0100` ending at tick 524998. A single
write flip suppresses it. The [replay](spindle_axle_dial.py) uses the
finite light cone through the detector cutoff. The Lean proofs include
the closing cap, perpetual silence for the other result and the infinite
return sequence.
