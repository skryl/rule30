# Two natural contacts on the same clock cell

Site S+6 carries a request A over four consecutive 13-tick clock
samples. A later control V changes that same site to `A && !V`.
When blocked, the sampled value stays low forever. When enabled,
the sender produces a westbound packet. **No clock assignments
or interventions occur on the ordinary run.**

The high value is also the natural clock's value at these dates.
The first contact suppresses it when A is low. The second contact
can suppress a surviving high. This is a two-stage veto with a
finite window of retention. It does not provide arbitrary-duration
storage of a high against a low background.

## Row and times

Choose `m ≥ 1`, `B=533m`, `S=B−41`. Start with the phase-11 Canal
field at B. Flip offsets 2, 3, 5, 8, 12 from B. Set B+6 to A and B+14
to V. The eastern tail starting at B+321 is unrestricted.

| Tick | Raw measurement |
|---|---|
| 180, 193, 206, 219 | S+6 equals A |
| 223 | S+6 equals A and S+13 equals !V |
| 226 | S+5 equals A and S+10 equals A && V |
| 232 | S+6 equals A && !V |
| 337 | First 01 at S on input 10, together with packet 0x0adb |
| 1677m+216 | First vertical 1001 ending at −3 on input 10 |

The **entire column** at S+6 before tick 232 is independent of V,
including all intermediate ticks and initialization. For A=1 the two
ordinary trajectories first differ at that site exactly on tick 232.
Inputs 00, 01 and 11 never produce the stationary alarm.

## A local veto with no eastern tail assumption

In phase 1 through S, supply these thirteen bits starting at S+1,
least significant bit first.

```
(0x7e6 if A else 0x546) + ((!V) << 12)
```

This is the literal interface reached at tick 223. A three-tick
update gives A at S+5, a one at S+6 and `A && V` at S+10. Nine ticks
after contact, S+6 is `A && !V`. On every blocked input a closed
eleven-bit set is reached by the sixth tick. The station and all
stations to its west at intervals of 41 remain silent. S+6 is low
nine ticks after contact and every 13 ticks thereafter. The local
facts hold for every eastern continuation. The positive long-range
packet uses the larger initial-row hypothesis above.

## Two physical tests

1. Toggle S+13 at tick 223. Every reading at S+6 before tick 232
   remains unchanged. This single change replaces V with its opposite
   in the next slot and the resulting decision. On input 10 the
   alarm is suppressed forever. On 11 the packet now launches at tick
   311 and the first 1001 ends at `1677m+190`. The other two inputs
   remain quiet.
2. On the original sending input 10, clear S+6 at **any one** of
   the ten dates `180+13i` for `0 ≤ i < 10`. The station locks one
   tick later. From the edited sample onward that column remains low
   on the sampled phase, and −3 never reports. The proof uses the
   exact twelve-bit prefixes `0x574` and `0x974` on the sending orbit.

## Cyclic tag reading

Use [Release](../ballot_release/README.md) with parameters `p=!A, q=1, c=V`.
The program is `(0,1,01)` and the input word is

```
A 0 0 1 V A 1 0 0 !V !A
```

All readings use a common schedule. For commands 15–18, the four
retained samples of S+6 are literal operands of the tape readings.
At command 19 (tick 226), the complement of S+5 gives the head. S+10
marks a retained slot whose payload is the high at S+6. Thus the
word is `1` on 00 and 01, `0` on 10 and `01` on 11. At command 20
(tick 232), S+6 high means empty. Otherwise the tape is `1` and
continues forever. The late veto test leaves all readings through
command 18 unchanged. From command 19 through first empty or forever,
the readings agree with the source having V reversed.

The positive alarm inspects every tick of site −3 and does not consult
the command schedule. The source family remains bounded. As in Release,
a common two-cell clock supplies the periodic tail after the last
data-dependent transition. This construction supplies a second
autonomous contact at a fixed date. Raising m delays packet delivery,
without adding retention laps before that contact.

## Verification

`Canal.Ballot.Latch.machine` proves the ordinary tape and stationary
alarm result. `Ready.write`, `Ready.slot` and `Ready.blocked` give
the local transition. `Seed.prior`, `Seed.contact`, `Seed.display`,
`receiver` and `latch` cover the original and changed second control.
`Seed.cut` and `Seed.suppress` prove each of the ten erasures.

```sh
lake build Rule30.CanalBallotLatchTag
python3 -m research canal_ballot_latch 10
python3 -m research canal_ballot_latch 11 --change
python3 -m research canal_ballot_latch 10 --cut 9
python3 -m unittest discover -s tests -p 'test_canal_ballot_latch.py'
```
