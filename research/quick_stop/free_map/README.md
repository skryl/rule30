# Which prefixes can decide the clock?

Take the [site-3 oscillator](../free/README.md) with its usual
western field and `0xa5a8e` at sites 1 through 20. The next **ten
sites**, 21 through 30, define the profile i. Site 21 is the low
bit. Everything east of site 30 is initially free.

| Profiles | Conclusion |
| ---: | --- |
| 288 | Every continuation breaks the rhythm at tick 32 |
| 174 | Every continuation breaks the rhythm at tick 43 |
| 1 | Every continuation keeps the rhythm forever |
| 561 | Both outcomes occur, with a single-cell change between them |

At every break the five successive samples at **site 3** end in
`11101` for the first and only time. Every subsequent 45-sample
window has a disagreement eleven ticks apart. The prefix
classification uses the same receiver on all inputs.

## Two sharp bounds

**Thirty cells suffice to force permanent waiting.** The unique
profile doing this is i = 682. Its complete eastern prefix through
site 30 is `0x2aaa5a8e`, low site first. One ordinary cycle brings
every initial continuation into the neutral set. No prefix ending
earlier than site 30 forces waiting forever.

For example, put 30 at sites 31 through 44 in low-site-first binary
and zero farther east. Changing just site 30 takes profile 682 to
170 and gives a break at tick 109.

**109 ticks suffice to realize a break whenever the profile permits
one.** Among the 561 profiles admitting either outcome there is
always a positive and a permanently waiting input that differ at
one site between 31 and 44. Both inputs are blank east of 44.
There is also a uniform light-cone guarantee. The positive
certificate only needs agreement through site 104, and the negative
certificate only needs agreement through site 134.

Profile **960** makes this time bound sharp. No eastern continuation
can break the rhythm before tick 109. These two completions use the
same profile and differ only at site **33**.

| Sites 31 through 44 as integer | Result |
| ---: | --- |
| 38 | First accepted trial at tick 77, first break at tick 109 |
| 34 | Permanent waiting |

This bounds the **earliest achievable** break with a prescribed
profile. Other continuations can produce much later breaks. An
absolute bound on latency, or a family of arbitrarily late first
hits from unmodified rows, remains open.

## Read the evolving profile

Use the same classification at every actual trial boundary.
On the first profile outside the group of 561, the rhythm is
settled. The positive cases predict its first break exactly 32
or 43 ticks ahead. The forced negative profile can occur only
at initialization before the first accepted trial.

For any other starting profile, site 3 keeps repeating forever
**if and only if** every eleven-tick sample stays among the 561.
Before a decision, each observed prefix admits a pair of possible
continuations differing at one site. This is a statement about
conditioning on the current prefix. A particular unmodified row
already has a definite continuation.

For a simpler external check, first verify that the initial
seven-cell operand misses. Starting at tick 11, read just **sites
22 through 25** in increasing order every eleven ticks. The first
of the words

```text
1100    0110    0111
```

predicts the unique break **32 ticks later**. If none occurs, the
rhythm continues forever. For example, on the `0x21a5a8e` input
the first forced profile is at tick 1,342. The four-cell reading
succeeds at tick 1,353. Site 3 breaks at tick 1,385.

Both profile readings require the eleven-tick phase. The physical
alarm itself runs continuously at a single site with no observer
feedback or schedule.

## Proof and replay

The Lean entry point is
[QuickStopFreeMapReader](../../../Rule30/QuickStopFreeMapReader.lean) in
`Rule30.Quick.Stop.Free.Port.Map`. The [Python replay](quick_stop_free_map.py)
can select a profile, find its one-cell switch and regenerate all
finite proof tables.

```sh
lake build Rule30.QuickStopFreeMapReader
python -m research quick_stop_free_map --validate
python -m research quick_stop_free_map 960
python -m research quick_stop_free_map 170 --suffix 30
python -m unittest discover -s tests -p test_quick_stop_free_map.py
```

| Lemma | Guarantee |
| --- | --- |
| `profile`, `unique`, `literal` | Every primed row has a unique profile read at the stated sites |
| `census`, `direct`, `nextRound` | 288 immediate short responses, 112 immediate long responses and 62 forced second trials |
| `renew`, `frozen`, `firstWidth` | Profile 682 and sharp minimum width |
| `breakAt`, `stay`, `pair` | Uniform completion bounds and one-cell switches |
| `coldIff`, `forcedIff`, `bothIff` | Exact classification under all eastern continuations |
| `lower`, `sharp`, `fastest` | Sharp 109-tick bound on earliest attainable report |
| `openAt`, `forecast`, `decision`, `unresolved` | The evolving ten-cell classification through every trial |
| `four_bit`, `returned`, `detector` | The four-site test after an initial miss |

Universal claims use covers of finite words with a separate
width for each state. At every ordinary step the proof checks
both choices of the first unknown bit. For the 109-tick lower
bound, 1,164 states across 67 time layers certify seven misses.
Existence claims use actual fixed initial rows. In particular, the
one-cell pairs never rely on choosing successive boundary bits
during an evolution.
