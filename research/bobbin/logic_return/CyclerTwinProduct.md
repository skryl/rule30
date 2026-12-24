# A fixed multiply-add script in the five-rule source

A single script reads three independently installed numbers. Only the two
delay words depend on `k`. The other fields hold a continuation `V`, an addend
`z` and a running operand `y`. Every variable can be arbitrarily large.
The source returns the full value `(k+1)y+z` as the running operand for the
next instruction.

```text
rear 4       left(k)   script(V)   right(k)   1^(5z)   4^y
15k+9 sweeps           prepared(V)             1^(5z)   (1^(5k+3) 4)^y
102 more               V                      4^((k+1)y+z)
```

Each digit denotes the phase of a high in the five-appendant source.
The initial binary queue has one five-bit slot per digit followed by four
low bits. The diagram records the high labels of the actual descendants.
It does not insert intermediate states.

## Why the same script works

The [delay proof](../../../Rule30/BobbinLogicReturnCyclerTwinProductClock.lean)
shows that the marker in the drift encoder repeats every three sweeps.
Its accumulated offset increases by one each time, so the encoder itself
repeats every fifteen sweeps. Thus the same word stored for seven sweeps
also works for `15k+7`. Two more sweeps release it between the delays.

The [arithmetic proof](../../../Rule30/BobbinLogicReturnCyclerTwinProduct.lean)
uses [Merge](CyclerMerge.md) to turn each 4 into two 1s and keep every 1.
Each original unit of `y` now accounts for `5k+5` units. Two sweeps change
1s into 4s. The fixed Scale division route then divides the whole count by
five. The older weighted-sum construction baked its weights into the phase
history. Here the stored arithmetic script, including the entire continuation,
is independent of all three operands.

The [chain proof](../../../Rule30/BobbinLogicReturnCyclerTwinProductChain.lean)
allows any finite sequence of pairs `(k,z)`. Every prefix finishes with the
actual running count and the remaining program on the same queue. When the
count is `2 · 5ⁿ`, any finite Scale plan can test and update that register.
For example, `k=5ᵐ−1` and `z=0` add `m` to the represented exponent.

## Cost and limits

The two delay fields together take at most
`60 floor((15k+8)/2)^3 + 150` high slots. The script uses at most
`39,795,304 + 25 |V|` slots. The other two inputs take exactly `5z+y` slots.
The delay is a special encoding of the multiplier, distinct from the plain
unary running operand. The compiler installs all operations in advance and
nested scripts can grow exponentially. No theorem regenerates the program or
turns the result into its own next delay. These are five-rule source results.
They do not establish a physical Rule 30 detector or universality.

## Literal binary replay

The [runner](bobbin_logic_return_cycler_twin_product.py) stores repeated
binary strings by shared concatenation. It applies the five original binary
appendants. It reads the final state once, after all operations.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_product 2 1 3 --post 01234
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_product 2 1 3 2 4 --post 023
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_logic_return_cycler_twin_product.py'
lake build Rule30.BobbinLogicReturnCyclerTwinProductChain
```

| Initial y | Pairs | Initial bits | Sweeps | Binary commands | Final labels at rear 4 |
|---|---|---:|---:|---:|---|
| 2 | (1,3) | 3,153,084 | 126 | 291,645,003 | `01234` followed by seven 4s |
| 2 | (1,3), (2,4) | 41,292,309 | 267 | 8,686,011,608 | `023` followed by twenty-five 4s |
