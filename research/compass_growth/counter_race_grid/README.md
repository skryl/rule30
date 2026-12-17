# A two-counter ternary program on independent input grids

One fixed ten-label program combines both input registers and
repeatedly divides by three until it finds a nonzero remainder.
Remainder one halts. Remainder two increments X forever. A single
reader follows every instruction on one Rule 30 orbit, using
the same incoming wave for all the successive quotients.

At each size n the initial registers vary independently over an
(n+1) by (n+1) square. The source halts exactly on **j ≤ i**.
The stationary `0011` detector on sites −2 through 1 gives the
same answer. Both languages are nonregular. The Lean proof also
establishes nonregularity of halting for this fixed source program
on ordinary binary register pairs.

**How the alarm works matters.** The physical alarm compares two
prearranged arrival times. Its upper wave also provides the
reader's raw debit and credit samples. The reader never sends a
message to the alarm. The proof connects a division computation
and a timing comparison on the same orbit. It does not derive the
physical alarm from the last division instruction.

## Inputs and outcomes

Split any binary word into halves. Let n be the length of the
longer half, using the first half for the extra bit on odd lengths.
Let i and j be the numbers of ones on the left and right. Set

    c = max(2n, n+2)
    C = 3^c
    X = 2 · 3^i
    Y = 3C + 3 · 3^j.

At length 2n every pair 0 ≤ i,j ≤ n occurs. X depends only on i
and Y only on j at that length. Neither the installer nor the
controller needs to compare the two indices.

The first pass adds Y/3 to the initial X. The full accumulator is
then transferred to Y. The result is

    M = C + 2 · 3^i + 3^j.

The following passes divide M by three. The first occupied low
place yields two when i < j and one when j < i. At a tie the two
contributions sum to three, carrying one into the next place.
The common high place remains above this calculation. Exactly
min(i,j) further zero remainders occur, plus one more for a tie,
before the decisive nonzero remainder. The number of passes is
unbounded on both halting and nonhalting inputs.

For each n, choose the left half with i leading ones and n−i
zeros. Any two such halves with i < i′ are distinguished by the
same right half of weight i′. A deterministic finite automaton
would need at least n+1 states after the left half. The same
argument with the two binary register fields proves the ordinary
source result. This use of independent fields follows the
[Grid](../../forward_loom/grid/README.md) counting idea.

## The ordinary table and the reader

| Label | Instruction | Positive or unconditional | Zero |
|---|---|---|---|
| ENTER | DEC Y | D1 | STOP |
| BEGIN | DEC Y | D1 | STOP |
| D0 | DEC Y | D1 | BACK |
| D1 | DEC Y | D2 | STOP |
| D2 | DEC Y | CREDIT | GROW |
| CREDIT | INC X | D0 | |
| BACK | DEC X | REFILL | BEGIN |
| REFILL | INC Y | BACK | |
| STOP | HALT | | |
| GROW | INC X | GROW | |

For a pass starting with registers (x,m), write J = 858x and
U = Y + 2X for the original inputs X,Y. Put T = 858(U−2x−m).
Only the first pass has nonzero x. The first reader position is
J, supplied at initialization. At ENTER on tick zero the raw
sample at J+14 is zero. Later passes start at BEGIN at site zero
on tick T+25 with a one at site 2.

After d paid Y units the registers are (x+⌊d/3⌋,m−d). The reader
sees these tests for d = 1 through m.

| Item | Value |
|---|---|
| Tick | T + 286d + 7 |
| Position | J + 286d − 18 |
| Tap p | J + 286d + 11 |
| Bit at p | 1 exactly at d = m |

All earlier debits write one to p+1 on the next ordinary tick.
CREDIT reads this write on each completed group. At the terminal
one, the actual label D0, D1 or D2 determines which zero arm is
taken. No pass lengths or quotient digits are supplied to the
controller.

For a zero remainder, let q = x + m/3. The reader moves 17 more
sites east, reaching 858q−1. Each successful BACK and REFILL
pair costs 858 ticks and moves 858 sites west. Coincidence with
the fixed site −1 is the X zero. The next BEGIN is at the origin
on tick 858(U−q)+25 with registers (0,q). At that instant the
original incoming front satisfies the q-unit invariant of
[Rebound](../counter_race_rebound/README.md) on the
observed sites.

The reader has one unbounded position and bounded transit control.
It moves at most one site per tick. Each instruction takes from 1
to 857 ticks. After initialization the position is tested only
against −1. The position, including its initial value 858X, is
external storage. The final GROW loop increments unconditionally
and uses no physical readback of X.

## Physical comparison and its limits

Install the [March](../counter_race_march/README.md) fields
with lower timer H and upper distance U.

    H = 3C + 7 · 3^i
    U = 3C + 4 · 3^i + 3 · 3^j.

All negative sites depend only on i at fixed n. The upper field
consists of 858X sites of ether, followed by the Y wave translated
east by this amount. Its three final ones start at 13+429U.
Consequently the absolute position of the upper marker depends
on both operands. This is a concatenation of independent lengths.
Every pair gives a distinct physical row. The total padded
interval and both infinite exteriors are fixed at a given n.

The lower discrepancy stays on or below site t−858H−44 at tick t.
At each pass the common carrier C ensures T ≤ 858H. Thus the
outward taps and writes stay ahead of the discrepancy. The
reader finishes its decision before the two fields can interfere
with those samples.

The detector fires for the first time at 858U+26 exactly when
U ≤ H, equivalent to j ≤ i. It stays silent forever otherwise.
On a positive input the source has already halted by this time.
The construction is specialized to these register combinations.
It gives no arbitrary-program compiler or universality result.

## Replay and verification

| Word | X | Y | First merged amount | Source decision tick | First 0011 |
|---|---:|---:|---:|---:|---:|
| 00 | 2 | 84 | 30 | 69792 | 75530 |
| 01 | 2 | 90 | 32 | 62356 | never |
| 10 | 6 | 84 | 34 | 62928 | 82394 |
| 11 | 6 | 90 | 36 | 85236 | 87542 |

The [Lean entry point](../../../Rule30/CompassGrowthCounterRaceGridResult.lean)
uses the namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid`.

- `Room.test`, `Room.written`, `At.advance` and `Follows.actual`
  certify the local instruction readings and transits.
- `Fit.first`, `Pass.scans`, `Pass.returns`, `Pass.handoff` and
  `Fit.rounds` follow the unbroken reader path.
- `Fit.stops`, `Fit.grows`, `report` and `deep` locate the actual
  source decisions, reports and arbitrarily deep branches.
- `encoded`, `uniform`, `Fit.translated`, `different`, `realizes`
  and `classification` give the input and outcome statements.
- `hard`, `hardAlarm` and `hardSource` exclude finite automata.

```sh
lake build Rule30.CompassGrowthCounterRaceGridResult
python3 -m research compass_growth_counter_race_grid 00
python3 -m research compass_growth_counter_race_grid 01
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_grid.py'
```

The replay performs ordinary packed Rule 30 steps, checks every
detector tick through 858U+26 and then checks the observed program
against an independent ordinary interpreter. It executes every
increment in a rejected sample through that horizon. Lean proves
the infinite claims. Replay cost increases quickly with n.
