# NAND selects between two preloaded commands

Every 312 ticks a computed NOR answer toggles exactly one of two
independent command bits. Both updated commands enter physical NOR
gates on the same tick. A NAND of the selector and the first data
bit supplies the next selector. One initial row specifies any
finite list of pairs. The far left repeats a single 466-site word,
and the right tail is blank.

## Replay

```sh
python -m research nand_pair 01 11 10 00 --extra 3
python -m research nand_pair 01 11 10 00 --extra 3 --flip 1 b
python -m unittest discover -s tests -p 'test_nand_pair.py'
lake build Rule30.NandArchive
```

The second experiment changes just one selector at tick 349,
site −172. At stage 1 the two old data bits are still 11.
The other command changes. This affects the following stages
until a NAND with first data bit 0 forces the next selector high.

| Stage | Starting tick | Old pair | Ordinary new pair | Changed new pair |
| --- | --- | --- | --- | --- |
| 0 | 0 | 01 | 11 | 11 |
| 1 | 312 | 11 | 10 | 01 |
| 2 | 624 | 10 | 00 | 11 |
| 3 | 936 | 00 | 01 | 10 |
| 4 | 1248 | 10 | 11 | 11 |

## Independent coding

The initial selector $x$ occurs at site 0 followed by 001.
The first pair occupies sites −466 through −1. The next pair
is immediately to its left. Use the following words in increasing
site order, with `A = 10110010000011` and `B = 10110010110000010011`.

| Left bit y | Right bit z | Packet |
| --- | --- | --- |
| 0 | 0 | `ABAAAABABBAAAAABBBAABAAAAAABB` |
| 0 | 1 | `ABAAAABABBAAAAABAABAABBAAAABB` |
| 1 | 0 | `AABAAABAAAAABBABBBAABAAAAAABB` |
| 1 | 1 | `AABAAABAAAAABBABAABAABBAAAABB` |

Each packet is chosen solely from its own two data bits. Changing
$y$ changes 60 cells between offsets 22 and 215. Changing $z$
changes 60 cells between offsets 262 and 365. The masks are disjoint.
Beyond the finite program use the 10 packet. The selectors then
alternate forever.

## One stage

Set $t=312k$ and $j=-154k$. The raw command addresses are
$L=-466k-251$ and $R=-466k-224$ in the frame moving right.
Address $i$ is physical site $i+u$ at tick $u$.

| Tick | Physical site | Reading |
| --- | --- | --- |
| $t$ | $j$ | Incoming bit $x$ followed by 001 |
| $t+9$ | $j-4$ | $\neg x$ between 1 and 0 |
| $t+10$ | $j-4$ | NOR answer $a=x$ |
| $t+36$ | $j-18$ | $\neg a$ between 1 and 0 |
| $t+37$ | $j-18$ | NOR answer $b=a$ |
| $t+155$ | $j-96,j-69$ | Old commands $y,z$ at $L,R$ |
| $t+160$ | $j-91,j-64$ | New commands $y\oplus\neg b,z\oplus b$ at $L,R$ |
| $t+161$ | $j-91,j-64$ | NOR answers $y\oplus b,\neg(z\oplus b)$ at $L-1,R-1$ |
| $t+312$ | $j-154$ | $\operatorname{NAND}(b,y)$ followed by 001 |

The two gates at relative tick 160 have a high marker on the left
and a zero on the right. The first reads the updated left command.
The second reads the updated right command. These observations also
hold when either or both of the two source answers $a,b$ are
changed independently on any stages in a diagnostic copy. The
second source receives the $a$ actually present, and the subsequent
operation receives the $b$ actually present.

The calculation needs only the register and the packet half-line
to its left. The unread packets are preserved exactly. The arbitrary
preloads are encoded at tick zero. The intervention test concerns
the two **source** answers. It does not assume the individual bits
at tick 155 can be changed without affecting later stages.

## A growing number of simultaneous reads

Define $K(0)=0$ and $K(n+1)=K(n)+2^{255+466K(n)}$. At tick
$312K(n)+155$ the original data of every pair $K(i)$ with $i\le n$
are present on their original addresses. Five ticks later all
these pairs undergo their original updates together. Each pair's
two physical NOR gates read the results. This follows from the
dyadic return of a finite right suffix and the fact that subsequent
changes to the sources lie strictly to its left.

This schedule returns the original preloads. The carried selector
is a single bit, and these results alone give no unbounded feedback
from the returning copies into the advancing selector.

## Lean proofs

The files use namespace `Rule30.NandPair`.

| File | Main results |
| --- | --- |
| [NandPair](../../../Rule30/NandPair.lean) | `valid`, `separate`, packed bounds for both choices and all data |
| [NandTransfer](../../../Rule30/NandTransfer.lean) | `preloaded`, `selected`, `complete`, `autonomous` |
| [NandPreload](../../../Rule30/NandPreload.lean) | `program`, `fixed`, `alternating`, `Circuit.pair`, `Circuit.next_choice` |
| [NandArchive](../../../Rule30/NandArchive.lean) | `Circuit.returned`, `Circuit.simultaneous`, `growing` |
