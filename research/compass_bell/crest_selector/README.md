# A population pulse chooses the next operand

A finite binary word w and two bits a,b determine a 264 + 510|w|
cell patch between a zero tail and the 26-site hidden tile. No inverse
or tag execution is needed. Each letter of w occupies its own fixed
510-cell interval. Its value affects only that interval.

Let h be the number of ones in w. The observer in this experiment
uses the data-dependent time T = 68 + 435|w| + 17h. At this tick
three actual Rule 30 sites contain

| Site | Value |
|---|---|
| T + 3 | h modulo two |
| T + 8 | a |
| T + 20 | b |

At tick T + 31, site T + 31 gives a when h is even and b otherwise.
The preceding population changes **which of two independent cells
has an effect**. The installer uses neither the count nor its parity.

On a separate diagnostic copy, flip just the site at T + 3. The
result is now the other operand. Instead flip just T + 8, and the
result changes exactly when h was even. Flipping only T + 20 has the
complementary condition. Turning off the single launch site in the
initial row gives zero at the same final sample for all four operand
assignments. These changes are independent checks of dependence.
Ordinary execution uses the unmodified patch.

## Layout

Use the period-17 pieces from HiddenTile.Pace. A zero is LLLLL
and a one is SSSSSSSSM in east-to-west order. Each letter shifts
the idle phase by seven modulo 17. Their travel times are 435 and
452. The 30-cell receiving packet immediately to the west has
period 34 on this idle clock. The installer advances the packet by
−68 − 435|w| modulo 34. The two phases 17 ticks apart give four
pairs of exact little-endian words.

| a | b | Even arrival | Odd arrival |
|---|---|---|---|
| 0 | 0 | 0x2c80aaa2 | 0x2c80aa1b |
| 1 | 0 | 0x1c6e79d3 | 0x1c6e79db |
| 0 | 1 | 0x1eb202b5 | 0x1eb202bd |
| 1 | 1 | 0x1eb381f7 | 0x1eb3830b |

The 30-cell template is jointly encoded from a and b. Its selector
and operand cells have the indicated meanings at reception. The
Lean proof checks every admissible arrival prefix, permitting an
unrestricted higher continuation. The relevant declarations are
`Selector.receive`, `Contact.read`, `Contact.answer`,
`Contact.select`, `Contact.first`, `Contact.second`,
`Selector.sole`, `Selector.control` and `Selector.outside`.

Run `python -m research compass_bell_crest_selector 01011 1 0`. Reception is at
2294. The answer is zero. Flipping the selector, left operand and
right operand on three separate runs gives 1, 0 and 1 respectively.

This is a moving computation with an observed contact time. It does
not supply a local halt detector or an unbounded queue.
