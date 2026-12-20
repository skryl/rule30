# Feeding a generated bit into another gate

A strip of `n` stations occupies `22n` initial cells between two blank
backgrounds. In one unmodified Rule 30 run, each station first writes a
bit. At a later date, it combines that bit with the preceding station's
result. The output of *every* station is a raw cell. The dates depend only
on the length of the strip.

[Physical law](../../../Rule30/RingReleaseLinkPhysical.lean) ·
[Intervention test](../../../Rule30/RingReleaseLinkEdit.lean) ·
[Scan convention](README.md)

## Example with two stations

Let station 0 compute `(1 AND 0) XOR 0` and feed the result into XOR.
Let station 1 compute `(1 AND 1) XOR 0` and feed the result into AND.
The initial running value is zero.

| Run | Generated bits before any change | Operands used | Running outputs |
| --- | --- | --- | --- |
| Ordinary | 01 | 01 | 00 |
| Flip only the first generated bit | 01 | 11 | 11 |

The ordinary AND receives zero from the first gate. On a separate
copy, complementing one cell at tick 32,767 changes the result of the
AND at tick 65,534. The same two ticks work for both copies. The initial
row and the second station's operand are identical.

Here is a direct replay in JavaScript. Bit `i` of the integer stores the
physical cell at site `t-i` at tick `t`. This prefix is closed under
forward evolution. The loop verifies the return at each stage, so the
example can use a shorter interval than the general theorem.

```js
function trace(flip) {
  // Concatenate two records in ray order, lowest ray first.
  const code = "0000010011100100111011" + "0000101001100101101011"
  let x = BigInt("0b" + [...code].reverse().join(""))
  const mask = (1n << 44n) - 1n
  const step = u => (u ^ ((u << 1n) | (u << 2n))) & mask
  const pair = i => [i, i+22].map(k => Number(x >> BigInt(k) & 1n)).join("")
  function advance() {
    const old = x
    for (let k = 1; k < 32768; ++k) x = step(x)
    if (step(x) !== old) throw Error("expected a prefix return")
  }
  advance()
  const operands = pair(13)
  if (flip) x ^= 1n << 13n
  advance()
  return [operands, pair(13), pair(21)]
}
console.log(trace(false)) // ["01", "01", "00"]
console.log(trace(true))  // ["01", "10", "11"]
```

The middle entry is the late value on the two original operand rays.
It gives the incoming value XOR the operand, independently of the
chosen gate.

## What to put on the tape

Number the stations from zero, starting on the right. A station has
three independent input bits `a,b,c` and a choice of gate. Uppercase
letters in the next line denote complemented input bits. Read the line
from the smallest ray index to the largest.

```text
offset    0             13 14     21
          A0AAbBbABaC00 1  gggggggg
```

Each initial data cell depends on at most one input. In particular,
the only copy of `c` is its complement at offset 10. The eight final
bits depend only on the instruction.

| Gate | Outputs for zero, one, two high inputs | Gate bits |
| --- | --- | --- |
| Clear | 000 | 01010011 |
| NOR | 100 | 00010011 |
| XOR | 010 | 00111011 |
| NAND | 110 | 01110011 |
| AND | 001 | 01101011 |
| XNOR | 101 | 00100011 |
| OR | 011 | 00011000 |
| Set | 111 | 01011000 |

These are the eight **symmetric** binary truth tables. For station
`j`, let `v` be zero at the start of the strip and the preceding
station's output otherwise. The general theorem uses two dates.

| Date | Ray index | Raw cell value |
| --- | --- | --- |
| `2^(22n) - 1` | `22j + 13` | `m = (a AND b) XOR c` |
| `2^(22n+1) - 2` | `22j + 13` | `v XOR m` |
| `2^(22n+1) - 2` | `22j + 21` | `gate(v,m)` |

All gate outputs share the second date. Their order is spatial.
The readout can take any single output directly without folding the
earlier gates itself.

## What the proof checks

The [local proof](../../../Rule30/RingReleaseLink.lean) tracks the
two scan states together. Write C, W, H for cold, warm and hot.
The first 13 cells leave the first scan in H if the computed bit is
zero and C otherwise. The second scan still holds the incoming value.
The next raw one writes the computed bit, leaving the first scan in
W or H. The second scan may now receive **either** bit at this address.

The leading zero of every gate maps both W and H to H in the first
scan. This matters because the first scan still knows the unmodified
operand. The remaining gate cells bring the first scan back to C and
put the chosen function of the supplied operand and incoming value in
the second scan. [One station](../../../Rule30/RingReleaseLinkBand.lean)
and [an arbitrary chain](../../../Rule30/RingReleaseLinkFlow.lean)
make the induction precise.

`Link.only` and `Link.arbitrary` prove the diagnostic for any subset
of generated operands on the infinite physical row. There are no edits
to other cells. `Link.update` proves the ordinary operation separately.

This is a finite, programmed scan. It gives one bit of running state
and a physical way to consume many independently computed results.
It still needs a way to generate and reuse the next program on the
same orbit. The scheduled moving cells do not provide a stationary
halt alarm.

```sh
make orbit_fast
python3 -m research.general.ring_scan.ring_link
python3 -m unittest tests.python.general.test_ring_link
lake build Rule30.RingReleaseLinkEdit
```
