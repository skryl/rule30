# Experimental period-29 register

This is a search lead. The active transitions below passed finite
replays. **Closure over arbitrary program lengths remains unproved.**
For a proof of NC¹-hardness, see the independent
[balanced twelve-tick construction](../complexity/BALANCED.md).

At time t the bit at moving coordinate j is the ordinary cell at j+t.
A trit at cut j is 2 when this bit is high. Otherwise it equals the
bit at j+1. In this frame the western bits evolve by XOR with the OR
of their two eastern neighbors.

The dormant trit cycle is `00001212020212121212121220122`. One
59-cell plate with westernmost bit first in the low bit of
`0xe3d4ef7e573d80` shifts the cycle by one tick. A second plate of
35 cells with bits `0x6e5a9ca00` passes it without a shift. The
installer uses only the clock phase and each literal slot choice.
A whole slot always shifts the cycle by 151 ticks modulo 29.

The candidate signal is an early change of the trit, in one of five
clock phases 26, 14, 2, 12, 28. Call them states 0 through 4. The
59-cell plate A sends these states to 12340 with transit times 45,
45, 38, 44, 55. B consists of plates `100000101001011111001000000`
followed by twenty A plates, where 0 is A and 1 is the 35-cell
plate. B appears to send the states to 12043 with transit times
1981, 1981, 1988, 2009, 1977. The final twenty A plates give the
front time to recover. We have yet to show that recovery is
sufficient under all additional commands.

| Instruction | Execution order | Destinations |
| --- | --- | --- |
| 0 | AABBABB | 14230 |
| 1 | AABBBBA | 14023 |
| 2 | ABABBAB | 32410 |
| 3 | ABBAABB | 13204 |
| 4 | ABBABBA | 12034 |

These **abstract** permutations generate all sixty even permutations
of five states. With the proposed timing table, each row takes
10,309 cells and 8,085 ticks plus the final phase minus the initial
phase. A common physical sample for state 2 after n instructions
is at t = 8,085n − 24 and site t − 10,309n + 1. It tests the
earliest possible arrival. The replay samples this site directly.
It uses no schedule computed from intermediate states.

~~~sh
python -m research.general.lamp_stop.carrier29 0123401234
python -m unittest tests.python.general.test_lamp_stop_carrier29
~~~
