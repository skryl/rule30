# Sieve

A fixed 24-command cyclic tag program has a stationary Rule 30
alarm on every pair of independent bit fields of length `3^d−1`,
for every d ≥ 0. Each field is unrestricted. A separate flag b
enables the last token. Write m and k for the fields' populations.
The following four conditions are equivalent.

* The tag program reaches slot 22 with a one at the head.
* The installed Queue clock makes a sequence of raw moves to a
  marked command.
* Site zero breaks its 101-tick rhythm.
* The word `00100` occurs at sites 0 through 4.

The criterion is **b = 1 and m = k**. Even restricting to b = 1,
a deterministic one-pass scanner of the raw tape needs at least
`3^d` states at that length. The reader can be chosen separately
for each d.

Every positive completes d generated division passes before
the first mark. On negatives the tape stays nonempty and issues
nonempty appends arbitrarily late. The five sites stay on their
original periodic stock forever.

## Why a marked parse can mislead

Every b = 1 tape, including every rejected one, sends a high at
the comparison site. The moving Queue presents the **entire same
42-bit word** at the designated address, with the marked phase.
The parse is unique. On equal populations this is the actual
first marked command. On unequal populations no command of the
computation occurs at this epoch. There is no raw report at any
step. The physical receiver rejects that complete spurious parse.

On a positive, flip only the generated head cell at its arrival.
That edit erases the moving mark and leaves the stationary clock
unbroken for all time. On a b = 0 input of equal populations,
flipping the low at the corresponding position instead creates
a report. On unequal populations either bit gives permanent
silence. These interventions concern separate diagnostic runs.

## Cyclic tag table

Let `e(r,j)` be r bits with one high at zero-based position j.
The four tokens are U = e(8,0), C = e(12,1), E = e(24,2) and
G = e(24,3). The program removes one bit per command. On a one,
it appends the indicated word. The slot advances modulo 24.

| Slot | Appendant |
| --- | --- |
| 0, 12 | U |
| 1, 9, 17 | C |
| 2 | E |
| 3, 7, 10, 11, 15, 18, 19, 23 | G |
| all others | empty |

The initial tape consists of 24-bit frames. Use one e(24,0),
then the bits of u and the complements of v, each at position
zero of a fresh frame. Follow these by `2^d` copies of e(24,1),
then E if b = 1 or G if b = 0. The raw length is
`L = 24(2·3^d+2^d)`.

The first sweep produces `U^(3^d+m−k) C^(2^d) E` on b = 1.
With an even number of C tokens, each full triple of U tokens
copies one U and each pair of C tokens copies one C. A remainder
of one or two U tokens moves the high of E to slot 10 or 18.
It becomes a perpetual G and E can never return. The initial
number of U tokens lies strictly between zero and `2·3^d`.
Only m = k survives d divisions. It reaches U C E, where the
third bit of E enters slot 22. The b = 0 tape starts with G in
place of E and never produces E.

Write `W(r) = Σ(8·3^i+12·2^i+24)` over i from 1 through r.
On a successful tape, at command `L+W(d)−W(j)`, for every
`0 ≤ j ≤ d`, the real raw Queue parse is `U^(3^j) C^(2^j) E`.
Its first mark is command `J=L+W(d)+22`, with payload one,
21 zeros, U, C. Each prior move uses the positive duration
certified by the same clock.

## What the installation supplies

The reference phase, command address `3J`, payload, pair field
sizes and finite patch length depend only on L. The encoder
computes a **candidate time**. With P the Queue header period,
the time is

    t = P · (launch(3J, payload) − launch(0, raw(d,u,v,true))).

It uses the raw mask bits with the last frame forced to E even
when b = 0. This shifts the contact site and time with the raw
launch. It uses neither population, a comparison of the fields,
a trajectory scan nor a supplied halt verdict. The western
preimage is prepared for this candidate. The eastern part
retains the real moving Queue taps. Every tick after installation
is ordinary Rule 30.

The selected high is the head of a generated command on positives.
As the false positives of the bare parse show, the contact value
alone does not authenticate it. The physical second test uses
separate copies of the raw fields. It recomputes population equality
in the orbit, in parallel with the moving Queue computation. This
is a prepared rendezvous for one program and input family.
Extension to an unscheduled mark or universal program remains open.

## Physical receiver and dates

At the contact the [Mirror](FORWARD_LOOM_MIRROR.md) field has
`q = (2(3^d−1))²` packets, preceded by a single test for zero.
Each packet holds a setter and two literals in separate fixed
strips. They compare ordered pairs from u followed by complemented v.
With H the number of matches, the transit time from a bit s is

    4666 + 7890q + 34(H + 1 − s).

The matched population satisfies H ≥ q with equality exactly at
m = k. The common threshold is `D = 4666+7924q`. Only a high
and a tie produce the arriving pulse at D. An inverting Elm
receiver then launches the disturbance toward site zero.
With `A = t+D+12965`, the physical contact is at
`1469+2381q−Elm.site A`. The first word starts at sites 0 through
4 at tick `Elm.date A−40`. The first failure of the 101-tick
comparison at site zero occurs at `Elm.date A−18`, dated by
the newer sample. The observer needs none of these dates.

## Verification

Import `Rule30.ForwardLoomSieveResult` and open
`Rule30.ForwardLoom.Sieve`. The main declarations are `works`,
`generated`, `genuine`, `rejected`, `authentic`, `shielded`,
`reverse`, `hard`, `bound`, `simulation` and `initialized`.
The clock and inverse construction are exact but very large.
The formal verification derives the all-time statements without
a numerical simulation of the full cone.
