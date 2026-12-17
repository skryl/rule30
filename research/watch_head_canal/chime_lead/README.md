# A phase-qualified Queue prefix before the Chime write

[Chime](../chime/README.md) extends to arbitrarily many
earlier Binary Queue commands without resetting the command rank.
The fixed oscillator stays on its 13-tick rhythm until the terminal
signal. Its exact face 0110 distinguishes the writer from every
earlier real launch. A second, moving display shows that writer's
output 0110. All sixteen interventions at the display have the
same outcomes as in Chime.

There are two qualifications. The installer computes a prospective
write window from the entire prefix and fits an inverse strip. The
display is a redundant copy on the six low-order period-two taps.
It is read by a passive observer. Its sites differ from the slow
Queue's high-order data taps. The proof does not transfer the
intervention result to those high-order taps or obtain an
unprepared arrival date.

## Source and clocks

Use the raw table (0110, empty, empty, empty), with phase zero
marked. Choose any sequence of independent ternary letters. For
each letter repeat the corresponding block three times.

| Letter | Block |
| --- | --- |
| 0 | 0000 |
| 1 | 0010 |
| 2 | 0100 |

Then add 001000100100 and the final payload bit. For n letters
the prefix length is K = 12n+12. Each prefix command consumes a
real bit, with no nonempty appends. High decoys are unmarked.
No earlier tape contains adjacent ones. The terminal singleton
one writes 0110. The companion zero empties the queue silently.

A single P = 2048 Binary clock runs all commands. If a consumed
prefix is u, its elapsed clock periods equal

    span(u) = sum over i of (3−2u[i]) · 2^i.

At every genuine launch through the terminal singleton, the
stationary oscillator face on sites −3 through 0 reads 0110
exactly at that singleton. This same face recurs between launches.

The P = 2 clock on the same row has six additional visible taps.
Every 26 ticks its six-bit field advances through one of 64
possible words. Each occurs exactly once per 64 observations.
Use the unique offset 26j with 0 ≤ j < 64 where they give

* the bit indicating at most one remaining symbol,
* the current head, with empty defaulting to zero, and
* the first four symbols, left-padded with zeros on short tapes.

A six-step recurrence computes j from the word and the taps.
Every display fits before the next genuine raw command, preserving
phase modulo 13. Both terminal singleton displays have offset zero.
The output 0110 has offset 1066. That is the first 0110 among
qualified four-site displays. Bare occurrences need not be unique.
The stationary output detector needs neither timing convention.

## Installation and intervention

For prefix rank R set

    C = R + 85 · 2^K
    T = 2048C + 896
    D = T + 13.

The installer fits the Chime row D stations east at time T by
ordinary Rule 30 inversion. The width is 40T+574 between fixed
periodic tails. The payload chooses the target seed, so the
initial rows of the two payloads can differ at many sites. T and
the width are common to both. All prior stationary five-cell port
tests see the same idle word 11110. This construction does not
supply distinct benign traffic during those early commands.

On the positive run the raw completed tape is 0110 at 2048C.
The moving four-site display at T+170 coincides with the four
physical Chime assignment sites translated by 41D. The first
lost return of site zero occurs at 130T+2846. Changing the
display at T+170 to any of the other fifteen words prevents
every lost return, including comparisons across the edit. The
unedited negative stays quiet forever. The positive first-loss
date determines the complete ternary sequence.

With no optional letters, the writer starts at 22,784,000,
the display is at 735,816,746, and the first break occurs at
95,656,157,726.

Run `lake build Rule30.WatchHeadCanalChimeLeadIdle` to check all
proofs. The main results are `Lead.result`, `enabled`, `activeWrite`,
`diagnostic`, `distinct` and `idle`. Run
`python -m research watch_head_canal_chime_lead` for a reduced replay of
the clocks and short local transfer. It does not materialize the
full inverse strip. The Lean proof handles the full orbit.
