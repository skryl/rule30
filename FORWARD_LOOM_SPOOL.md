# One oscillator and a range of first exhaustion commands

Import `Rule30.ForwardLoomSpoolSimulation`.
`Rule30.ForwardLoom.Spool` uses a single Queue period, receiver
layout, zero-age parser, data width and site 2 loss test per length.
Even with both operands held fixed there are ⌈n/2⌉ different first
exhaustion command counts at raw length 58n. Changing the weight
varies an actual preceding Queue computation.

## Inputs

Use the same cyclic tag program (10, ε, ε, 01) as
[Fold](FORWARD_LOOM_FOLD.md), with U = 10 and V = 01. Take n ≥ 1,
1 ≤ b ≤ n, 0 ≤ c ≤ n and n/2 < z ≤ n. In tape order concatenate

| Segment | Raw contents |
| --- | --- |
| Prefix | 4n−b−z blocks, with 3n−b−2z copies of 0011 and n+z copies of 0000, in any order |
| Middle | U^(16n+2c) V^(6n−2c) |
| End | V^(2b) |
| Newly written suffix | V^(2z−n) |

When b ≤ c and c is a power-of-two divisor of n the first actual
empty command count is

    112n − 4 popcount(n) − 4 − 4z.

When 3c < b the tape stays live forever. The remaining cases
have no claimed correspondence between alarm and exhaustion.
The allowed regions include every b = 4^i, c = 4^j, n = 4^k
for 0 ≤ i,j ≤ k. Even restricting z to n and fixing the Hamming
weight to 25n gives no regular separator. See `first`,
`permanent`, `allTimes`, `fixedWeight` and `hardPhysical`.

## A literal preceding computation

There are 27n−2z ones in the whole input w. The installer recovers
n from length and z from this count. It removes the last 2(2z−n)
bits and prepends 2z−n copies of 0011 followed by n−z copies of
0000. This changes every input and produces an older tape W of
length 60n. Neither operand is parsed or compared.

The first 4z commands on W write precisely the removed V tokens
at the tail and reach the unmodified raw w at phase zero.
`Valid.reaches` proves this in the source program. `Past.previous`
proves that the board for w really is a moving frame of the board
for W taken at this same launch. The offset is computed by the
difference between the Queue launch ranks of w at address 12z
and W at address zero, multiplied by the common period P.
No tag interpreter runs during installation. There is no per-input
choice of production table or clock speed.

The address 12z is part of the external Queue interpretation.
`Past.reverse` tests every proposed initial address up to 12n and
every proposed raw tape up to length 58n with one zero-age reference,
without being given z. `Past.faithful` proves injectivity.
`Past.raw` preserves the unique positive waits on the literal
program table. `Past.history` identifies an actual calibrated
cell at every legal launch up to the remaining horizon.
`genuine` identifies the terminal cell with the receiver pin.

## Timing and limits

In the notation of Fold, put T = P 2^I for the common aperture,
where I = 112n − 4 popcount(n) − 4. Let F be P times the sum of
the sorted rank of W and the preceding rank difference above.
On every accepting tape F equals P times the literal initial rank
of w at address 12z. At one length, all positives are frames of
the same physical row.

| Observable | Value |
| --- | --- |
| Contact tick | T − F |
| Contact site | 159 + 104T − F |
| First missing beat on b ≤ c | 314 + 209T − 3F |
| First spatial 0011 | 315 + 209T − 3F |

Distinct positive words have distinct contact ticks, sites and
first losses. Increasing z decreases each of them strictly.
See `linked`, `launchDate`, `distinct`, `ordered`, `correct`,
`beat`, `word` and `initialized`.

On a negative the stationary column has exact least period eleven.
The unaligned singleton at contact falls inside an actual wait
after processing the entire current input and all new V tokens
from its own prefix. On a positive, removing only the true empty
cell removes all empty parses and restores every beat forever.
See `periodic`, `ghost`, `unaligned`, `crossing`, `single`,
`erased` and `veto`.

The physical oscillator needs no external timing or parser. The
setup still chooses a known absolute horizon and inherits Fold’s
pair wiring, displacement calibration and inverse strip. The number
of ones determines the prehistory and hence a candidate remaining
command count. This extends the timing range within the promised
family. It does not yet detect a previously unknown command count
on arbitrary cyclic tag inputs.
