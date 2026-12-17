# A NOR result selects which command changes

A single 1 between two blank tails produces an infinite sequence
of pairs of command addresses. Each pair starts with two ones. A
physical NOR gate supplies a selector bit. Exactly one command is
toggled, and each updated command controls a different NOR gate.
The ordinary orbit uses **both destinations**, in alternating order.

The addresses are fixed in coordinates moving right. Address $j$ at
tick $t$ is the raw bit at physical site $j+t$. All observations
below refer to actual cells, including each marker, command and answer.

## First two visits

Run `python -m research nor_router` to check the unedited history. In the left
and right columns the number in parentheses is the address.

| Tick | Selector output | Left command after seven ticks | Right command after five ticks |
| --- | --- | --- | --- |
| 2144 | NOR(1,0) = 0 (−2690) | 0 (−2700) | 1 (−2693) |
| 2178 | NOR(0,0) = 1 (−3346) | 1 (−3356) | 0 (−3349) |

The first changed command at −2700 is read at tick 2151.
NOR(0,0) writes 1 at −2701 at tick 2152. The other command,
at −2693, still reads 1 at tick 2149. Its NOR writes 0 at −2694.
The second visit exchanges the two roles.

With `python -m research nor_router --replace 111` the only effective change
is to the first selector output. The other destination changes, and
the later visit still runs. Run all tests with
`python -m unittest discover -s tests -p 'test_nor_router.py'`.

## Three independent inputs

Write $x,y$ for the initial command bits at $j,j+7$, and $s$ for
the result at $j+10$. At the preceding tick the sites beginning
at $j+10$ form the NOR gate $1,\neg b,0$, where $b$ is the visit
number modulo two. Its answer is $b$. The rule in this frame is

$$
R_j(t+1) = R_j(t) \oplus (R_{j+1}(t) \lor R_{j+2}(t)).
$$

A diagnostic copy can change any subset of $x,y,s$ at the moment
the result is written. Every combination in the table holds at
every visit, even after **arbitrary choices at all previous visits**.

| Selector | Left command at +7 | Right command at +5 | Left answer at +8 | Right answer at +6 |
| --- | --- | --- | --- | --- |
| 0 | $\neg x$ | $y$ | $x$ | $\neg y$ |
| 1 | $x$ | $\neg y$ | $\neg x$ | $y$ |

The three raw sites of each reader are $1,c,0$, so its answer at
the next tick is $\neg c$. The receiver at $j+7$ writes to $j+6$.
The receiver at $j$ writes to $j-1$.

## How the next router is restored

Number the visits $2r+b$, with $b$ either 0 or 1. The time and
left address are

$$
t = 2144 + 896r + 34b, \qquad
j = -2700 - 1792r - 656b.
$$

The second phase begins 34 ticks after the first, and the next pair
begins 862 ticks later. The spacing is fixed. In the left-moving
frame with coordinate $j+2t$, the entire setup is in the first
1607 sites. A packed integer represents this section. Shifting it
left by two and XORing with the OR of its unshifted and one-step
shifted copies computes the next section. Its right exterior cannot
affect these bits. The Lean kernel checks that the next section one
tick before selection is exactly the prescribed one for both phases
and all eight assignments to the three inputs. This gives an
induction along the single-site orbit.

## A growing array that returns together

Every later change is strictly to the left of both reader windows.
All earlier addresses therefore continue evolving as if later tests
were absent. On blank right tails, every finite right-moving suffix
returns after a power of two ticks. For pair $r$ a sufficient period
is $P(r)=2^{3357+1792r}$. Define the fixed subsequence

$$
K(0)=0, \qquad K(n+1)=K(n)+P(K(n)).
$$

At phase $b$ of pair $K(n)$, the complete suffix from the left
reader marker of pair $K(i)$ in the same phase has returned for
**every $i\le n$**. Five and seven ticks later all their command
pairs are read again. Six and eight ticks later the two sets of
answers recur. The two phases are 34 ticks apart. Both the addresses
and the observation clock are independent of the diagnostic choices.

These waits are enormous. The Python replay uses direct simulation
for the consecutive visits and checks all 16 restorations. The
simultaneous returns follow by divisibility in Lean.

## A second, denser schedule on the same seed

A separate set of observations uses $t=49+16i$ and $j=-84-32i$.
At $t+7$ a NOR writes 0 over 1 at $j$. At $t+8$ the inverted bit
is a command to a different gate. At $t+10$ the next NOR writes 1
at $j$ and that command is immediately read. In a diagnostic copy
flip either output or both. With flips $a_i,b_i$, the first reader
answers $a_i$ and the second answers $a_i\oplus b_i$. The 36-cell
left-moving section returns for the next address in all four cases.

On this schedule the two reader phases at offsets 0 and 4 recur
after each positive multiple of $2^{85+32i}$. The complete
right-moving section down to the marker returns with just the
command toggled by $a_i\oplus b_i$. A fixed sparse subsequence
has simultaneous returns. The two schedules use separate
diagnostic copies of the same unedited orbit.

## Scope

The conditional update and expansion are autonomous. The initial
commands are always 11 and the selector alternates. The bit from
the selector determines which command changes, as the three-input
tests establish. Free choices of those inputs are diagnostic.
The observation clock is external and the common returns repeat
the original interface. A separate [NOR handoff](../nor_handoff/README.md) links a previous answer
to a new pair. An unbounded chain of such updates, a programmable
tape and a fixed-site alarm remain open.

## Lean files

| File | Main statements |
| --- | --- |
| [NorRouter](../../../Rule30/NorRouter.lean) | `Window.selector`, `Window.readers`, `Window.reset` |
| [NorRouting](../../../Rule30/NorRouting.lean) | `produces`, `raw_before`, `raw`, `routed`, `autonomous` |
| [NorNetwork](../../../Rule30/NorNetwork.lean) | `shared`, `returned`, `simultaneous`, `growing` |
| [NorStream](../../../Rule30/NorStream.lean) | `ordinary`, `right`, `untouched` |
| [NorChannel](../../../Rule30/NorChannel.lean) | `Section.Covers`, `Section.closes` |
| [NorWriters](../../../Rule30/NorWriters.lean) | `first_read`, `second_read`, `autonomous` |
| [NorRecall](../../../Rule30/NorRecall.lean) | `restored`, `reread` |
| [NorSync](../../../Rule30/NorSync.lean) | `simultaneous`, `full_return`, `growing` |

The first three files use namespace `Rule30.NorRouter`. The remaining
files use `Rule30.NorStream`. The two proofs share packed arithmetic
and the [NOR sweep](../nor_sweeps/README.md) interface.
