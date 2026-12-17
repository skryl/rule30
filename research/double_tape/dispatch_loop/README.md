# A carry can operate the next guarded digit

`Rule30.DoubleTapeDispatchLoop` starts an autonomous arithmetic loop on the
same row that computes a two-counter reply. The high bit flows through a
physical digit write, a register, a carry copy, then the next command.
Changing any one of those copies reverses all later sampled answers.

The theorem names below are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch`.

## End-to-end result

`Counter.horizon` compiles any table and state and reports whether the
machine halts by the specified step. `Counter.completeCount` takes a
proved cutoff. `Counter.small` applies the uniform cutoff for **all
tables with at most five labels**, with no restriction on the initial
natural numbers. The output predicate is `Loop.Counting`.

1. Read the first temporal word `0011101110` at physical site zero.
   The following bit is the answer `q`.
2. Start timing the rounds on the **last tick of the word**. The first
   command is at site +1. Alternate lanes A and B using the table below.
3. At round `i`, the count is `(2*q + i) mod 4`. On every round
   `4*n+1` the overflow equals `q`. It is a single inverted cell.
4. Flip the copied carry in any round `i`. Every later sample
   `4*n+1 > i` then gives `!q`. The first reply remains unchanged.

The lower half-line is ultimately periodic and the upper half-line is
eventually zero. Its periodicity proof gives existence and does not
claim a short practical period. No observation horizon is needed to
define the row or run the loop. The finite horizon in
`Counter.horizon` belongs to the simulated source problem.

## Physical coordinates

Each round begins at physical time `T` and site `J`. Add these offsets.
A leading ¬ means complement the observed cell.

| Field | Tick | Site |
| --- | ---: | ---: |
| Incoming high bit | 0 | 0 |
| Incoming guard | 0 | 1 |
| Low clock bit | 4872 | −4872 |
| Written digit bit | 4872 | −4866 |
| Next low bit | 5383 | −5122 |
| Overflow | 5391 | ¬(−5103) |
| Carry copy, A | 5411 | ¬(−5136) |
| Carry copy, B | 5411 | ¬(−5123) |

A advances `(T,J)` by `(5514,−5239)`. B advances it by
`(5521,−5233)`. At the new command the guard is true again.
`Loop.flag.physical` and `Loop.copied.site` connect the moving-frame
formulas to these exact physical sites.

## The path through one round

Write `u` for the incoming command. The lane bit `c` is zero on A
and one on B. The lower program supplies the lane and a polarity `b`.
In the counting loop `b = c`. Arbitrary sequences of pairs are also
supported by `Loop.forever`.

* `Loop.prepare.send` first supplies 608 zero digits, enough for the
  [two-register packet](../dispatch/README.md) to form under any
  higher material. The next digit, initially one, becomes `1-u`.
  The lower word 4946 or 4947 puts the selected lane at the new edge.
  After 63 more zero digits the packet phase is `u XOR c`,
  independently of its original phase.
* At the register opening, exactly one enable is high. The selected
  register increments, and its carry is copied 28 ticks later. This
  copy is `u XOR c`. The B sum is `u AND c`, and enable A is `!c`.
* `Loop.release.send` puts that same carry back into a guarded command.
  A consumes one new ray in 138 ticks and B consumes two rays in 145
  ticks, timed from the packet. The next command is the copy XOR
  `(c XOR b)`, hence `u XOR b`. The following program is independent
  of the incoming high bit.
* For the alternating program, `Loop.Started.increment` proves
  `new + 4*overflow = old + 1` at every round. `Loop.Started.persistent`
  proves that a one-cell edit changes every later incoming high bit,
  written digit and copied carry. `Loop.Started.reversed` gives the
  reversed overflow readings in absolute coordinates.

The two phases of the lower program supply the low clock bit. The high
bit is the circulating state. This construction does not supply an
unbounded high register or an autonomous instruction stream for arbitrary
two-counter machines.

## Installing the loop

Let `T` be the last tick of the first tag on the original installation.
`Code.graft` inverts only rays below `1-T` to supply the lower program
at tick `T`. `Code.preserve` leaves every site on or above this ray
unchanged forever. The new program starts with the same two zeros
immediately below the command. Together these facts preserve the first
tag and its answer (`Code.launch`). The new lower tape is ultimately
periodic by `Loop.attach.periodic`.

On the original installation there is also a shorter test.
`Code.reroute` changes only site +1 on the last tag tick. This reverses
the next answer at zero. The first 16 openings have unchanged enable
and register sites. After 448 ticks the entire controller has the
opposite lane with a phase determined by that lane. The same test is
available eight ticks later at site −7, and so on.

## Checking the result

```sh
lake build Rule30.DoubleTapeDispatchLoop
make preload_fast
python3 -B -m unittest discover -s tests -p 'test_double_tape_dispatch*.py' -v
python3 -B -m research double_tape_dispatch_loop 0 --rounds 6
python3 -B -m research double_tape_dispatch_loop 1 --rounds 6 --flip 2
```

The Python checker reconstructs the exact portion of the infinite
program needed for the requested observations. It evolves one cone
through the first reply, all register writes and the last outgoing
command. The examples use the same horizon-one decrement table. Both
reply at tick 65025. Input zero produces counts `2,3,0,1,2,3`.
With input one and a change to round two's carry, the counts are
`0,1,2,1,2,3`. The final overflow has changed while the first reply
remains zero.
