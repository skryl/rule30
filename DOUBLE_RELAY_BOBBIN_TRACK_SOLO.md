# A stationary sample per command and a single integer

On the fixed eight-rule [Script latch](DOUBLE_RELAY_BOBBIN_TRACK_LATCH.md),
one station at site 0 reads every generated command and announces each
moving singleton event in advance. The listener starts at the first high,
even when recording begins partway through preparation. After that it
uses **one raw bit per command**. A single unbounded integer determines
the next sample date, the calibration, the update and the alarm. Neither
the initial tape nor its length is supplied.

For every two-counter table and starting state, an announcement occurs
iff the machine halts. In that case there are infinitely many, eventually
one every forty commands. All intervening ticks are quiet. The listener
can give the exact ordinary tick of the corresponding moving opening.
Measured from release, this tick exceeds **2,396,745 times** the
stationary announcement tick.

An edit anywhere in the generated part gives a precise check on causality.
Flip site 0 only at the sample of command i, for any i at least the length
of the initial tape. The later physical moving head bit for i flips. All
earlier stationary announcements survive, and **all announcements from
that sample onward disappear**, even if every subsequent recording bit
is arbitrary. This includes any new dates that might have been introduced
by the edit. The disarming rule belongs to the external listener.

## Reading the endpoint

The fixed Track grammar allows a bounded automaton to identify the last
bit of every valid input. Skip the common Weave-encoded panel. A symbol
frame is a run of zeros, a copy of the bank, and another run of zeros.
Its first high identifies the symbol by its address plus the fixed
position of the first high in the bank. The symbol determines the frame
length. The automaton skips to its end and either starts another frame
or accepts the terminal frame. Any further bit destroys acceptance.

The raw Weave records for 0 and 1 begin with 1 and 0 respectively. Only
the first of each eight bits is used while looking for the frame's first
high. Both automaton counters are bounded by
`7 + 8 * (bank.length + 20 * B)`. In particular all the compiled words
are prefix-free. The bound depends only on the fixed controller.

## The integer

Start at z = 0. Read n as the number of consecutive odd low octal digits
of z. Before the first 7 among these digits, a 3 or 1 records an input
low or high respectively. Apply the endpoint automaton to this prefix.

* Before acceptance, the low n octal digits encode the consumed prefix
  and the high quotient holds the provisional appends.
* Once accepted, z is the actual elapsed strobe count of the n-th opening.
  Its high quotient is the entire current Queue body. Each body digit is
  4 for low and 6 for high.

Let d = 8^n. The raw site is sampled at `g + Diagonal.date p (3*n+1)`,
where g is the fixed eastern displacement. Compare against the bare clock
at phase `9*d - u % (8*d)`. Use u = z once accepted and u = z % d
otherwise. A difference reads a high. On a high append the
current rule's Queue body to the high quotient, and use stride 1. On a
low append nothing and use stride 3. Before acceptance the provisional
append field moves up one digit. After acceptance the low digit of the
quotient plus the measured stride must be 7. A mismatch permanently
disarms the listener. The reserved state z = 2 never occurs on a valid
run. Skips in the recovered address also disarm it.

At an accepted endpoint with n divisible by eight, the literal quotient
9,586,982 means exactly the encoded singleton. Announce at the current
sample if its stride check also succeeds. The moving opening is at P*z,
using the register just before the update. The gain follows from the
stationary sample bound below g + 4*P*d and the singleton's launch count
9,586,983*d. The initial launch count is at most d and g is at most P.

## Scope and checks

This is an external calibrated decoder. The register grows and contains
unbounded information, including the initial tape after it is read.
The proof accounts for persistent state between query events. Computing
dates, keeping time between samples and evaluating arithmetic still
require external resources. The result leaves open a bounded local
Rule 30 receiver or blind arming after the first high has passed.

In `Rule30.DoubleRelay.Bobbin.Track.Solo`, see `End.accepted`, `End.free`,
`schedule`, `precise`, `margin`, `causal` and `exact_cut`. The fixed
interpreter results are `Fixed.every`, `Fixed.controls`, `Fixed.intrinsic`,
`Fixed.machine`, `Fixed.recurrent`, `Fixed.train` and `Fixed.cut`.

Run `python3 double_relay_bobbin_track_solo.py`. The raw demonstration
uses the small one-rule Queue of [Witness](DOUBLE_RELAY_BOBBIN_TRACK_WITNESS.md).
Its measured dates are 15, 22, 33 and 39. Editing tick 33 disables the
listener and changes the moving bit at 32,320. The tests also evolve
raw rows with variable original words 1, 01 and 001.

A separate arithmetic cross-check feeds the calibrated heads of the
eight-rule `010` latch from actual cyclic tag steps. Compact frame
fixtures of the form `0^k 1 b c` avoid expanding a full Script board.
Through command 320, word 0100 gives marks at 120, 160, 200, 240, 280
and 320, while 00100 gives none and 000100 starts at 240. Flipping the
calibrated head at 200 leaves just 120 and 160 on the first word.
