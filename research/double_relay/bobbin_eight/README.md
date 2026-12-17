# An expanding eight-phase queue with aperiodic control

One eight-rule cyclic tag program expands every positive unary input. At
the end of every round, a generated head decides whether to append two
records. Behind exactly the same older output, the presence or absence
of those records controls a second write in the next round. The sequence
of choices is **never eventually periodic** on any positive seed. Every
finite binary string occurs as a choice prefix for some seed.

[EightTap](../../../Rule30/DoubleRelayBobbinEightTap.lean) proves that both writes
can be read at actual cells on one ordinary Rule 30 orbit, using the
[moving Queue](../../compass_queue/overview/README.md) as in [Bobbin Twin](../../forward_loom_bobbin/twin/README.md).
The external reader still has to locate command openings on that orbit.

## The literal table

Let P = 10000000, W = 0100, U = 0010 and V = 0001. Start at phase
zero with P repeated n times. Powers below denote concatenation.
Each step consumes one bit, appends the indicated word only for a high
bit, and rotates the phase modulo eight. Exhaustion freezes the source.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Appendant | W | U | Pᵃ | Pᶜ | ε | V | Pᵇ | ε |

The growing example fixes (a,b,c) = (3,2,1). The
[three passes](../../../Rule30/DoubleRelayBobbinEight.lean) work for any natural
a,b,c. Write n = 2m+r with r equal to 0 or 1. Times count single binary
commands from the start of this round.

| Time | Phase | Whole queue |
| ---: | ---: | --- |
| 0 | 0 | Pⁿ |
| 8n | 0 | Wⁿ |
| 12n | 4r | (UV)ᵐ Uʳ |
| 16n | 0 | P raised to the next count |

In Wⁿ the highs alternate between phases 1 and 5. Each appendant
has four bits, so the length itself makes the third pass start at 0
or 4. The highs of UV then hit 2 and 7, or 6 and 3. A trailing U
uses phase 6. Thus the next count is am for even n, and (b+c)m+b
for odd n. The tape never empties before command 16n when n is
positive. [Run](../../../Rule30/DoubleRelayBobbinEightRun.lean) proves the
exact recurrence, its iteration and both directions of exhaustion.

## A choice, a return and another write

With (3,2,1) the new count is ceil(3n/2). Two commands before the
round ends, the phase is 6. For adjacent counts 2m and 2m+1 the older
output is identical. [Pin](../../../Rule30/DoubleRelayBobbinEightPin.lean) and
[Return](../../../Rule30/DoubleRelayBobbinEightReturn.lean) give these queues.

| Relative command | Even branch | Odd branch |
| ---: | --- | --- |
| 0 | 01 P^(3m) | 10 P^(3m) |
| 1 | 1 P^(3m) | 0 P^(3m) PP |
| 2 | P^(3m) | P^(3m) PP |
| 2+24m | W^(3m) | PP W^(3m) |
| Next appendant | ε | W |

Command 0 in this table is the generated phase-6 decision. Phase 7
ignores its bit. After the older records have passed, phase 0 sees
the first bit of W or the first bit of P, respectively. So the
optional write controls another actual append, even with arbitrarily
many intervening records. The even column requires m positive.

The source counterfactual `redirected` starts with b,d and P^(3m)
at phase 6. Changing only b selects the entire later run from count
3m or 3m+2, independently of d. These counts have equal parity. One
further round makes their difference 3, so the following decision
flips. This edit is on the source tape. The physical theorem below
uses unedited Rule 30 trajectories.

## Control across rounds

[Grow](../../../Rule30/DoubleRelayBobbinEightGrow.lean) proves the lift identity.
If F(n) = ceil(3n/2), then for every k and z,

    F^k(n + 2^k z) = F^k(n) + 3^k z.

Adding 2^k preserves the first k parities and flips the next. Starting
at 1 and adding 2^k exactly when needed realizes any prescribed
length-L prefix with 1 ≤ n ≤ 2^L. This is a choice of initial unary
length, with no subsequent control input. Two distinct counts always
separate since their difference is 2^k times an odd number for some k.
An eventually periodic decision sequence would give two different
counts with identical infinite future parity sequences, impossible
because F increases strictly on positive inputs.

The physical theorems `both`, `arbitrary` and `changing` apply these
results to both writes in each round. If the round starts at source
command T, the two command numbers are T+16n−2 and T+16n+24m.
For either command t at its authenticated opening u, let j = 3t.
Read one cell at tick u plus three times 2^j panel periods, at the
laboratory site equal to that tick plus the moving tap j+1. The two
samples equal the same branch bit. Each is linked to the exact
next queue including its conditional appendant. The delays and tap
addresses grow. These results do not give a stationary detector, a
physical one-cell edit redirecting the trajectory, or universality.

## Other tables on the same records

* (1,2,1) gives the accelerated Collatz map n/2 on even counts and
  (3n+1)/2 on odd counts. The simulation makes no claim about convergence.
* (1,0,3) empties exactly for n = 0 or a power of two. For positive
  accepted n, the first empty command is 32n−16. Even counts halve
  and 1 goes to 0. Every larger odd count becomes a positive multiple
  of 3, a forward invariant set. [Power](../../../Rule30/DoubleRelayBobbinEightPower.lean)
  also proves that every two different record counts can be distinguished
  by a common suffix of P records. The exhaustion language is nonregular.

## Replay

```sh
python3 -m research double_relay_bobbin_eight --prefix 10101 --steps 5
python3 -m research double_relay_bobbin_eight 7 --table collatz --steps 13
python3 -m research double_relay_bobbin_eight 16 --table drain --steps 8
python3 -m unittest tests.python.double_relay.test_double_relay_bobbin_eight
```

The first command chooses seed 25. Its first two generated decision
commands are 398 and 1006, with returns at 688 and 1464. Python executes
the literal cyclic tag commands and checks the queue at each pass, the
two decision bits and the return. Lean supplies the moving Rule 30
interpretation without numerically expanding the panel delays.
