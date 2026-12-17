# A clock that can control another instruction

[Program the clock](https://rule30.computer/#circuits?demo=clocks&mode=latch) · [Compare the two loop speeds](https://rule30.computer/#circuits?demo=clocks&mode=loop&t=3852) · [Rewrite and reread a bit](https://rule30.computer/#circuits?demo=clocks&mode=memory&t=2688)

The [signed counter](../weighted/README.md) stores an integer in the position of a
moving reader. A separate 40-cell clock makes one bit of a running count
available to the next instruction. A 230-cell clock can test equality
modulo four, store the answer, and act on it again.

Both circuits work with ordinary Rule 30 on the integer line. Every
program packet is present at tick zero. Diagnostic copies let us change
a single cell to check which later results depend on it.

## Seven instructions on the 40-cell clock

Start in trit 0 or 2 to encode bit 0 or 1. A 400-cell `write` packet
takes 264 ticks to put the bit into the clock. Each following instruction
occupies 760 cells. Its running time is $504+12\delta$ ticks. At each
checkpoint the bit is the cell at offset 26 from the clock's left edge.
Starting from bit 0 it equals the parity of the sum of the deltas.

| Instruction | $\delta$ from 0 | $\delta$ from 1 | New bit |
| --- | ---: | ---: | --- |
| `hold` | 0 | 0 | Same |
| `flip` | 1 | 1 | Inverted |
| `clear` | 0 | 1 | 0 |
| `set` | 1 | 0 | 1 |
| `add_if_odd` | 0 | 2 | Same |
| `add_if_even` | 2 | 0 | Same |
| `subtract` | −4 | −4 | Same |

A 340-cell `read` packet takes 240 ticks to restore the corresponding
16-cell trit. Another `write` can follow immediately.

```sh
python3 -m research phase_latch flip add_if_odd subtract
```

The three changes are $+1,+2,-4$. The clock ends in phase 1 and the
total delay $h$ is −1. To read the signed total without knowing it in
advance, place the initial trit at $272n+236$ for $n$ instructions. Give
the program repeating B tiles on its left. At tick $528n+504$ the trit
begins at $20h$, in this case −20. The first mismatch with the B tiles
in $[-80n,40n+15]$ gives both the trit and the delay. The two trit words
differ from B first at offset 8 and offset 1 respectively.

[Inspect the packet words](../../../docs/phase-latch.json) ·
[Check all seven instructions, the timing formula and the decoder in Lean](../../../Rule30/PhaseLatch.lean)

## The same bit controls every round

Repeat `write, flip, add_if_even, read` on the left forever. This
background has a 2,260-cell period. Put trit 2 at site 0 with zeros on the
right. The phase after the first flip is zero, so `add_if_even` takes
528 ticks. The next time it takes 504. The trit and clock transfer the
stored value back and forth without any external action.

| At the start of `add_if_even` | Tick | Site of the phase bit | Value | Ticks to next round |
| --- | ---: | ---: | ---: | ---: |
| First round | 780 | −354 | 0 | 1,548 |
| Second round | 2,328 | −1,066 | 1 | 1,524 |
| Third round | 3,852 | −1,802 | 0 | 1,548 |

The two-round cycle takes 3,072 ticks and moves 1,448 cells left.
Flip just cell −354 after sampling tick 780. The response differs
at site −610 at tick 1,284. The order of the two durations reverses.
At every $k\ge1$, the cell at site $-354-1448k$ and tick $780+3072k$
now reads 1 in the edited copy and 0 in the ordinary run. The same test
works starting at any later pair of rounds.

```sh
python3 -m research phase_latch --loop 3
python3 -m research phase_latch --loop 3 --flip 0
```

[ClockLoop.lean](../../../Rule30/ClockLoop.lean) proves the two timing choices,
the response after 504 ticks and the permanent difference. Both orbits
obey Rule 30 at every tick after the diagnostic edit.

## Test a residue, then write it back

The four-phase clock has 230 cells. Its first 16 cells encode trit 1 in
every phase. Bits at offsets 89 and 125 give the low and high bits of
the phase. A single `B` tile increments the phase modulo four in 12 ticks.

| Packet | Width | Ticks | Result |
| --- | ---: | ---: | --- |
| `B` | 20 | 12 | Phase $q+1\bmod 4$ |
| `read` | 1,182 | 912 | Bit $b=1$ exactly in phase 2 |
| `write` | 1,404 | 864 | Phase $2b$ |
| `conditional` | 1,326 | 804 or 828 | Phase $1+b$, with 24 extra ticks for $b=1$ |

The readout is an extended trit of 70 or 80 cells with the answer at
offset 8. The ordinary [trit program](../packets/README.md) can use the first
16 cells. The write packets use the longer encoding.

To test a unary count $n$ for divisibility by four, start in phase 0
and wait $n+2$ tiles before `read`. At tick $12n+936$, the answer is
site $-8n-278$ when the initial clock starts at 0. The same cell can
be read for every initial phase, giving a test of $(q+n)\bmod4=0$.

```sh
# Four increments and two extra dwells, followed by a conditional write
python3 -m research clock4 6c
# Each number is a dwell count. Every command includes a read and a write.
python3 -m research clock4 --phase 2 0 1c 2 3c
```

The repeating memory circuit starts in phase 0 or 2 and alternates just
`read` and `write`. It has a fixed 2,586-cell left period. Every 1,776
ticks the register advances 810 sites left, carrying the same bit.
Flip offset 124 from either state. The next trit answer changes, and so
does every later clock and trit answer on this schedule. The intervention
leaves the first 16 cells of the clock unchanged.

```sh
python3 -m research clock4 --phase 2 --loop 3
python3 -m research clock4 --phase 2 --loop 3 --flip 1
```

[Inspect the four phases](../../../docs/clock4.json) ·
[Verify each physical operation](../../../Rule30/ClockFourData.lean) ·
[Check composition and indefinite retention](../../../Rule30/ClockFour.lean)

## Why finite checks prove endless operation

[Channel.lean](../../../Rule30/Channel.lean) checks a transition for each possible
24-cell ending of the unread wire. It advances three ticks at a time,
discarding any site whose result could depend on the unknown cells to
the right. Every twelve ticks the ending must remain intact. Adjacent
packets on the left therefore keep their values in a frame moving right
at one cell per tick.

After a packet of width $w$ and duration $t$, a register starting at
$j$ reappears at $j+t-w$. Its width and interpretation may change.
The proof retains the next unread packet at its left edge. The
[periodic extension](../../../Rule30/PeriodicChannel.lean) applies this argument
to every finite prefix of a single fixed infinite stream. No later
instructions are supplied by an observer.

The examples show that physical data can control how long a later
instruction takes. The recurring clocks use only two or four phases.
Testing zero modulo four also accepts 4, 8 and every other multiple of
four. A reusable test on an unrestricted integer and a mechanism for
growing and revisiting data would go further.
