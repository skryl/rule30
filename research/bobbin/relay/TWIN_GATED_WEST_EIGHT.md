# A six-input gate moving west through an autonomous orbit

The same six-cell gate fires indefinitely, once every eight
ticks. Its output becomes its own first input. The whole field west
of the gate is restored at **every** firing, for arbitrary data on
the east, even an infinite stream. For a finite nonzero launch the
eastern word grows by nine cells a turn and retains all the initial
information.

[Gate and feedback](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightGate.lean) ·
[Complete eastern word](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightWord.lean) ·
[Growth and injectivity](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightGrowth.lean) ·
[Uniform recurrence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightForever.lean) ·
[Physical witnesses](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightPins.lean)

## Launch and motion

At sites −1, −2, −3, … place the following two fragments in
order, repeating the second one forever.

```text
00110
10000000110000010110001100110101110101000101011011010010010111111
```

On and east of site zero, place anything. At tick 8j read the six
bits from site −j through −j+5 as a little-endian number w.
At tick 8j+8, site −j−1 holds bit w of `0x2138213a2138313a`.
The five cells and period 65 have moved one site west. This needs
no edits, commands or observation to continue.

The six cells realize every input on initial rows. There are
23 high outputs among 64 possible assignments, so the top
coefficient of the Boolean polynomial over GF(2) is one. Each
lower-degree monomial has even weight in the full table. Hence
the gate has degree six.

For finite support on the east, write W for the entire eastern
word starting at the current gate, again little-endian. One turn
uses the operation

```text
H(x) = x XOR ((x >> 1) OR (x >> 2))
W'   = H applied eight times to (13318 + (W << 16)), then shifted right by 7.
```

The integer 13318 packs the preceding 16 cells. Left permutivity
sends the last differing bit of any two finite words nine places
farther east relative to the gate. This proves injectivity on
every number of turns.

## The feedback pin keeps mattering

At a visit, fix the last five inputs. Call the visit sensitive if
the two choices of the first pin yield different outputs. Call it
a forced high if both choices give one. The proof gives two
bounds that hold **on every orbit with this western profile**.

* Every six consecutive visits contain a sensitive visit.
* Every twelve consecutive visits contain a forced high.

These are properties of the local truth table under the actual
five neighboring bits. They do not assert that the running machine
flips the first bit or that both possible histories occur. In
particular a sensitive visit can preserve a high.

For each bound, make a graph of six-bit or nine-bit prefixes
respectively. To form all possible next prefixes one needs seven
additional eastern cells. Permit them to vary freely at every
step, which can only add paths. Remove outgoing edges at visits
of the desired kind. The [two ranks](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightRank.lean)
bound the remaining path lengths by 5 and 11. Lean checks the
rank inequalities by [bit-parallel evaluation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightVerify.lean)
on all 65,536 sixteen-bit assignments. The [window lemma](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightWindow.lean)
then transfers the checks to arbitrary rows.

## A single deep change comes back through the gate

Compare a blank east with a single high at site +1024.
Lean proves differing outputs at tick 5632. At tick 5640 the
two input words are 32 and 33. The other five pins now agree,
leaving just the previous output to account for the next
difference. At tick 5648 the two physical outputs are zero and
one. The original western profile is identical in both launches.

The [independent replay](bobbin_relay_rail_twin_gated_west_eight.py)
also checked these larger examples on the native AVX-512 runner
through tick 524288. The last column gives the first observed
turn with identical other pins and a different, sensitive first bit.

| Changed site | First different turn | First different tick | Isolated return turn |
|---:|---:|---:|---:|
| 1024 | 704 | 5632 | 705 |
| 2048 | 1375 | 11000 | 1376 |
| 4096 | 2717 | 21736 | 2729 |
| 8192 | 5377 | 43016 | 5457 |
| 16384 | 10500 | 84000 | 10562 |
| 32768 | 21725 | 173800 | 21728 |
| 65536 | 43921 | 351368 | 44194 |

These first dates and the larger distances are numerical evidence.
It remains open whether arbitrarily distant stored bits can affect
this gate, whether the data admit repeated controlled reads and
writes, and how to implement an unbounded program and halt signal.

[Six tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight.py)
cover the launch, truth table, ranks, entire finite word and
physical samples.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightPins
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight --deep
```
