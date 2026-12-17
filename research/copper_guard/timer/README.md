# Two raw reads to advance the moving queue

The [head sequence](../beacon/README.md) can now be followed
without parsing candidate tapes, scanning for the rear edge or
maintaining a tape-length counter. The same physical orbit gives
exactly the same genuine appointments, including the empty one.

The reader needs the current command rank k, the absolute strobe
number n, the clock's tap coordinates and the fixed instruction
lengths. It uses the literal head and program header at n, then
one more raw tap no later than the next appointment. It does not
modify the orbit.

**The unbounded timer still carries computational information.**
One timing bit is the next logical head before any append. The
reader still schedules inspections at unbounded distances and times.
This does not give a fixed local halt signal.

## The command

Let `K = 2^k` and let b be the bit at tap k + 1 at strobe n. In
ordinary coordinates the cell is at `tap(k+1) − station + P·n`
at tick `P·n`. Form

```text
Z = n − (3 + 2b) K
```

Use natural subtraction. If `Z < 4K`, the tape is empty. Otherwise,

1. Take `F` to be the highest power of two at most Z.
2. Read the appendant from the physical program header for slot k.
   Use the empty word on zero. Let A be its binary body.
3. Set `d = K` on one or `3K` on zero. At strobe `n + d`, read
   tap k + 2. Call this bit y.
4. Compare y with `floor(Z/(4K)) mod 2`. Add a correction of zero
   if they agree, or `4K` if they differ.
5. Advance to rank k + 1 and strobe `n + d + F·A + correction`.

The first strobe is the same initial age plus the first polarity
correction as in Beacon. The table shape and the calibration of
moving tap positions are still needed. The correction at each later
step is computed online. There is no lookahead beyond the next
appointment.

## Why it works

At a true launch of `b :: w` the strobe identity gives

```text
Z = D + 4K · (1 + body(w))
0 ≤ D < 4K
```

Here D is the current polarity bias. The body bounds put Z in
`[4K·2^|w|, 8K·2^|w|)`. Thus its leading power F is precisely
the write multiplier. On empty the literal bit is one and Z is D.

At the second observation the bias has not advanced. The new tap is
the clock reference toggled by the parity of `body(w)`. The timing
bit tested in step 4 is the parity of `1 + body(w)`, so the correction
is exactly Beacon's tape-independent correction. This also explains
the information the timer exposes. That bit alone is `w.headD true`.

A diagnostic head flip changes every accepted wait, even allowing for
arbitrary later changes, because the two heads give different residues
modulo `4K`. Reversing only the later sample changes the next appointment
by exactly `4K`. Both diagnostics flip one ordinary cell at one tick and
then resume Rule 30.

## Results and checks

The modules share the prefix `Rule30.CopperGuardTimer`.

| Suffix | Main results |
| --- | --- |
| base | `offset`, `scale`, `terminal` identify the scale and empty case |
| Delay | `tailBit`, `corrected` give the second observation and timing parity |
| Move | `valid`, `online` give the full Move equivalence and sample bounds |
| Run | `contact` proves identical appointments for every rank |
| Result | `outIff` gives the empty test for every guarded program. `pairIff` preserves the marked halt word |
| Cause, Edit | `headEdit`, `popEdit` give the physical interventions |

```sh
lake build Rule30.CopperGuardTimerEdit
python3 -m research copper_guard_timer
python3 -m unittest discover -s tests -p test_copper_guard_timer.py
```

The finite checks cover 20,440 arithmetic cases and the small
unmounted five-rule film used for Beacon. They reproduce all three
earlier contact sequences, check immediate empty and exercise 72
single-cell interventions. The native runner independently checks
50 unedited moving windows and a post-flip light cone when available.
The full mounted and infinite statements come from Lean.
