# A stationary receiver with finite control after the first capture

The [37-bit signal line](../ferry/README.md) can schedule its next
capture without keeping an unbounded number at the port. A second
auxiliary line converts the timing of a pulse into two local control
signals. One begins the next capture. The other tags its last pair.
The same two lines are reused throughout the computation.

Import `Rule30.TrackLyricWestProbeTapsPipeCM`. The names below are
relative to `Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple`.
For every two-counter program and initial state, `Pipe.fixed` and
`Pipe.twin` prove that the receiver reports exactly when the source
terminates. The two theorems use the complete eight-phase compilers.
They allow arbitrary initial contents of both auxiliary lines.

**What remains external.** The receiver observes sites 0 and 1 of an
unedited Rule 30 orbit. The startup survey at site 0 still uses a
growing calibration to learn the input length N. It supplies a reset
and a final tag for the first capture. After this tag the only external
input to the live control is a pair of raw bits per tick. Each
auxiliary site has finitely many states for a fixed compiler, but the
number of sites used grows without bound. The report is produced by
this auxiliary receiver. Finding a raw fixed local halt signal within
Rule 30 itself remains open.

## Timing of a visit

Let P be the period of the installed header, C the maximum appendant
length, r the number of rules and K = 8^C. The compilation fixes these
constants independently of the source program and input. Use B for
the Queue body, with octal digits 4 and 6 for bits 0 and 1, low digit
first. On a genuine opening k ≥ 1 with opening time t, initial tape w
and current tape v, write

    A = P · 8^(N+1+Ck) = 2^(m+1)
    T = A + t
    D = 3A/4
    H = A/2 + (P/2) · (B(w) + 1 + 8^k · (B(v) + 1)) + 1.

The circuit receives the D samples at ticks T−D+1 through T.
The measured highest occupied lane is H. These quantities describe
the run in the proof. The control does not receive them after startup.

* On an empty tape the signal line returns a positive report at
  T + 2(D−1). This is the unique transition to the permanent off state.
* On a live tape the last surviving slow return arrives at age s = 3H
  after T. The controller uses this return to time both boundaries of
  the next visit. Earlier returns may also arrive.

`Pipe.commanded` identifies the configuration at every actual visit.
`Pipe.genuine` characterizes the report at an arbitrary tick, including
the negative case of a run that continues forever. `Pipe.unchanged`
identifies exactly the same event as the earlier one-register design.

## A clock made of adjacent cells

At the last tag, reset just the origin of the timer. The origin emits
one carry per tick into a binary counter. At a new site the first
carry coinciding with a marker at one-third speed creates a tap.
This creates taps at positions x₀ = 0 and xⱼ = 2^(j−1) for j ≥ 1.
At age u+xⱼ a mature tap holds bit j of u. Its two-bit count saturates
at three. An outward pulse from the anchor at age A sees a count of
two exactly at tap m. This fixes the far end F = xₘ = A/4. No list
of tap locations has to be loaded into the line.

Four trips of length F suffice after the slow return.

1. At each tap read the corresponding binary digit z of s. Recover
   a bit b of H by taking z XOR the low bit of a three-state carry q,
   then replace q by floor((q+3b)/2). A bounded pointer skips the
   period prefix and the first octal group, then marks the first
   eligible odd digit. Its position gives the instruction modulo r.
2. Return from the far end, skipping the high sentinel. Mark the first
   remaining one as the end address. At the head mark the three higher
   bits a, b, c give the current head as b AND (a XOR c).
3. Travel out again writing the low m+1 bits of the command duration
   Δ. With n = k + length(v), appendant y and α equal to 1 for a high
   head or 3 for a low head, this duration is
   Δ = P · (α · 8^k + B(y) · 8^n). The actual writer halves its
   finite buffer, adds α at the head mark and adds 2B(y) at the end
   mark. A low head selects the empty appendant.
4. Return the final buffer u = floor(Δ/A) to the port.

`travelBound` gives s+4F < 4A. The anchor and the next two returns
of the first clock arm the port exactly at age 4A. The periodic
comparison has settled by then. At each positive tap the round trip
of 2xⱼ ticks costs precisely 2^j, so complementing the local bit
compensates for the delay. The root compares directly. A westbound
chain of conjunctions therefore matches at exactly the ages congruent
to Δ modulo A.

Count these matches from zero starting at age 4A. The reset and tag
ordinals are K/4 + u − 5 and K + u − 5 respectively. The meter
saturates at 5K + 8. Both control pulses are unique. In particular
`Pipe.retained` proves that the tag still arrives exactly on time when
the previous signal line is disconnected at the reset.

## Finite state and reuse

`Pipe.gate` uses only a cell and its two neighbors. At interior cells
it ignores the port inputs (`Pipe.interior`). A reset front travels
one site per tick. The arriving front replaces stale data and masks
the untouched neighbor. `Pipe.clean` proves that all sites behind
the front agree with a clean execution, even with stale flags ahead.

Here is a direct bit budget from the field types. Let b(n) be the
ceiling of log₂(n), and let L satisfy P = 2^(L+1). A straightforward
per-field encoding of the new timer needs at most

    33 + b(L+4) + b(3r) + 3b(r) + 2b(4K+8)

bits per cell. This counts the reset bit, the clock, the scanner and
the writer. The port additionally stores a five-way mode, a four-way
arming phase, one value below 4K+8 and one meter value at most 5K+8.
The 37 bits per site of the original signal line are separate. This
budget counts the record fields directly. The Lean proofs operate on
the records and their bounded types.

`Pipe.tick` has five modes. Idle and prime use the two startup flags.
Wait advances both lines and listens for a report or reset. Sample
feeds raw pairs while continuing the timer with blank inputs. On the
final tag it restarts the timer at its origin. Off is absorbing.
`Pipe.autonomous` proves independence of both startup flags in the
wait and sample modes. `Pipe.propagate` proves the transition to the
next actual visit, with the same physical lines and their old contents.

## Reproduction

```sh
lake build Rule30.TrackLyricWestProbeTapsPipeCM
python -m research track_lyric_ripple
python -m unittest discover -s tests -p 'test_track_lyric_ripple.py'
python -m unittest discover -s tests -p 'test_track_lyric_ferry.py'
```

The first Python check updates the timer cell by cell on a small
synthetic fixture with P = 4, C = 2, A = 512 and s = 1,149. It starts
with stale data, supplies extra early slow returns and disconnects the
old input on the first reset. Every armed tick is checked against the
expected residue 32 and high part 3. The observed reset is at age
9,248 and the final tag at 33,824. The check continues for two more
periods to catch duplicates.

The second check skips transparent wire segments and tests the
digital scans on calculated ages from an eight-phase source. The
default panel `0111` and input `01101` give 64 checked successors.
The tests also cover panel `0` and input `0`, which reach the first
empty tape at visit 40 after 39 live successors. These Python checks
use synthetic inputs to the timer. The complete raw-orbit results
are the Lean theorems above.
