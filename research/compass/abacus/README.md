# A two-counter machine that drains a cyclic tag tape exactly on halt

For each finite two-counter program, the compiler constructs **one ordinary cyclic tag system**. The starting program counter and the two counter values affect only the initial word. A source stop is equivalent to each of the following events.

* The cyclic tag tape empties.
* The tape visits the singleton `1`.
* A one reaches the last instruction of the cyclic table.
* A genuine [Queue](../../compass_queue/overview/README.md) command opening falls at a power of eight in the panel's strobe clock.

All four equivalences hold for unbounded runs. On a halt the singleton and the marked visit coincide, exactly once. The next ordinary pop enters the absorbing empty configuration at phase zero. No earlier pop, including a padding bit or the middle of either pass, gives a false report.

**The physical timing qualification matters.** The Lean proof identifies the three tap readings at the terminal opening and also proves that every input has arbitrarily late unqualified copies of the same complete moving row. A continuously armed stationary Rule 30 detector remains open.

## Source and scope

Instructions increment either counter and jump, or test either counter, leaving zero unchanged on one branch and decrementing before the other branch. Both jump targets are explicit. An explicit stop or a missing instruction halts. Choosing fall-through for increment and the zero branch includes the CM2 convention in [Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16). Increment followed by positive decrement gives an unconditional jump without net counter change. For the classical universality construction see Minsky, *Computation: Finite and Infinite Machines* (1967), Chapter 14, Theorem 14.1-1.

The formal reduction starts from these two-counter semantics. It does not formalize the classical universality theorem or require an external source halting oracle. In particular a fixed source program gives a fixed cyclic table, fixed marked phase and fixed Queue header for all inputs. The compiler is effective and makes no efficiency claim.

## Two passes per instruction

Let `M` be the number of instructions plus two, `L = 4M` and `P = 6L`. One extra column stands for all missing instructions, and the final column is unused. The cyclic table has `P` entries, each at most `3P` bits long. With counters `a,b` write `N = 2^a 3^b`. A source snapshot at instruction `i` has phase `4i` and tape `D^N E`, using the missing-instruction column for any larger address. Initial zero padding reaches this phase from phase zero.

| Token | Bits | Length |
| --- | --- | ---: |
| D | 01 followed by zeros | L |
| E | 10 | 2 |
| B | 1 followed by zeros | P |
| T | 01 followed by zeros | variable |

Each D starts at phase `q = 4i + rL`, where `r` is the number of prior D tokens modulo six. Its one executes slot `q+1`. For an increment choose prime `d = 2` or `3` and emit `d` copies of B per D. For a conditional decrement emit one B whenever `r+1` is divisible by `d`. Thus the first pass produces `dN` or `floor(N/d)` copies. A stop produces none.

E starts at the phase for `r = N mod 6`. Its first bit executes slot `q`. Divisibility by either prime can now be tested using this residue alone. For a live instruction E writes the trailer T of length `P + 4j − (q+2)`, where `j` is the chosen destination column. The second pass starts at phase `q+2`. All B tokens have length P and therefore execute the same slot. They emit one D each on a successful decrement or increment. A failed decrement emits `d` copies of D per B and the trailer restores the remaining `r mod d` tokens. The one in T executes slot `q+3` and writes the remainder followed by E. Its trailing padding rotates to `4j`.

For stop, E writes `P−q−3` zeros followed by a single one. They run down to phase `P−1`, where the reserved rule emits nothing. Every live input token includes a zero after its one. Its one is therefore never a singleton while being processed. A separate check excludes the marked phase for each active slot. These facts protect the entire run, including a failed division that initially emits no B at all.

## Terminal strobe and physical copies

For the tape `w` after `n` pops define the Queue opening as

~~~text
A(n,w) = launch(3n,w) + 8^n = 8^n (body(w)+2).
~~~

The empty word has body zero. A leading zero gives `body+2 = 6 mod 8`. A leading one gives `8 (body(tail)+1)`, with odd factor one exactly for the empty tail. Hence `A(n,w) = 8^m` exactly for `w = 1` and `m = n+1`. This arithmetic identity is independent of the compiler.

Write `H` for the physical panel strobe period and `O` for the input launch. For this compiler, [timely](../../../Rule30/CompassAbacusDate.lean) proves that the existing Queue marked trial at pop `n` and ordinary tick `t` accepts exactly when the compiled pop reaches the terminal singleton after a quiet prefix and

~~~text
H O + t = H 8^(n+1).
~~~

At this tick `P` divides `n+1`. The moving panel is already at the empty launch with head rank `3n+3`. Its physical taps `3n+1, 3n+2, 3n+3` read **001**. These are separate sites determined by the board. They need not be adjacent.

[Later and falsePositive](../../../Rule30/CompassAbacusPulse.lean) show why a power-of-eight test alone fails. Every input reaches the same complete moving row at every sufficiently large such panel age, including indices with `P` dividing `n+1`. Even the local empty-command event holds there. The existing Queue trial checks the preceding commands. This uses an external observer. The alias statement compares translated rows, leaving open observations at fixed absolute sites or on a changed encoding.

## Checked modules

The namespace is `Rule30.Rotor.Front.Pair.Compass.Abacus`.

* [Machine](../../../Rule30/CompassAbacusMachine.lean) and [Table](../../../Rule30/CompassAbacusTable.lean) define the source, arithmetic and generated rules.
* [Path](../../../Rule30/CompassAbacusPath.lean) and [Pass](../../../Rule30/CompassAbacusPass.lean) track individual quiet pops and the two complete passes.
* [Orbit](../../../Rule30/CompassAbacusOrbit.lean) proves `exhaustion`, `singleton`, `marked`, `identify` and `normalized` for arbitrary programs and starting states.
* [Target](../../../Rule30/CompassAbacusTarget.lean) supplies a marked `Plan.Target` and both existing Queue observer reductions.
* [Power](../../../Rule30/CompassAbacusPower.lean), [Date](../../../Rule30/CompassAbacusDate.lean) and [Pulse](../../../Rule30/CompassAbacusPulse.lean) prove the opening signature, exact tick, real taps and copies on other orbits.

## Replay

~~~sh
lake build Rule30.CompassAbacusPulse
python3 -m research compass_abacus --illustration
python3 -m unittest discover -s tests -p test_compass_abacus.py
make orbit_fast
python3 -m research compass_abacus --native avx512
~~~

The default program transfers the first counter to the second. From `(1,0)` the source snapshots occur at pops 0, 196, 576 and 776. The last instruction is reached with a singleton at pop 863 and the tape empties at pop 864. The replay checks every cyclic tag transition, the Queue age increments, the power test and each source snapshot. The physical tick has 85,444 binary digits. A complete cell-by-cell replay of this compiled instance is impractical.

The optional raw Rule 30 example therefore uses a separate two-entry table with appendants `10` and the empty word. Input `01` reaches the marked singleton at pop one and drains. Input `10` repeats after two pops. At panel age 64, taps 4 through 6 at rays −28, −31 and −33 read 001 on both runs, at elapsed ticks 180,224 and 409,600 respectively. The right-moving calculation retains every ray from −33 to the blank exterior. The native option independently verifies both input strips and the pulse strip on the full light cone of the raw seed.
