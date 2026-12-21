# A computed bit rewrites every live copy

The five-appendant source can choose the next input bit using a live
total and apply the selected update across any number of separate
banks. One level of a binary decision tree consumes **five** copies
of the current bank. The [general selector](CyclerTwinStreamRepeat.md)
charges separately for each gap in its output. This smaller test
serves every gap simultaneously.

## The operation

The bank is a binary word. A zero is one high at residue 1 and a one
is one high at residue 2. At each node the program supplies a digit
`a`. Test whether the current bank length agrees with `a` modulo five.
The test itself provides the next [stream](CyclerTwinStream.md) bit.

| Outcome | Bit | Replace zero by | Replace one by | New counts from (x,y) |
| --- | --- | --- | --- | --- |
| Equal | 0 | 0 | 01 | (x+y,y) |
| Different | 1 | 10 | 1 | (x,x+y) |

The same bit selects a whole successor program, including its next
test address. Leaves may supply arbitrary final texts. No counts or
branch results occur in the installer. All paths in this compiler have
the same prescribed depth.

## Where the test happens

Each decision starts with 63 sweeps and takes ten more to finish. During
the 63 sweeps five copies collapse into five trains of `N` threes each,
where `N` is the live total. The retained copies are complemented.
Static control words are released in the gaps.

The first train shifts the entering write cursor by `N`. Between this
train and the other four is a marker made of `4−a` threes, five zeroes
and `a+1` threes. The first sweep through the trains and the marker
therefore emits just five copies of digit `N+4−a` modulo five. The four
trailing trains cancel the phase offset.

The high labels are still in the original binary queue. Its ten
entering write phases are forced by the following alternatives.

| Bit | Whole history | Phases at the five equal digits | Exit from the five digits |
| --- | --- | --- | --- |
| 0 | 0000044301 | 014111000 | 010222200 |
| 1 | 0000443010 | 014022000 | 014022000 |

Digit 4 selects the first row. Every other digit selects the second.
All five digits disappear in either case. One connector precedes them
and another follows them. Together they return the history shifted
by one sweep, ending at cursor zero. This verifies the feedback on
the autonomous queue.

On these same two histories, each complemented bank undergoes the
indicated substitution. In each gap four phase-zero sweeps open a
pair of programs. Ten fixed packets then operate on the last six
phases `044301` and `443010`. Each packet writes one selected label
for one trajectory and nothing for the other. Concatenation selects
arbitrary texts and restores both histories. All retained copies are
thus updated in parallel.

## What the cost bounds permit

For a tree of depth `n` and initial stream `w`, the terminal sweep is
`5 length(w) + 73 n`. The actual number of binary commands depends on
the data. The initial tape contains exactly `1 + 5n` seed copies.
Even with all later tests identical, the compiler still expands the
fixed texts. The shortest left and right packet lengths are 44 and
46. Encoding the next level multiplies the common lower bound by
at least 90. For `n > 0` and seed `v`, Lean gives the following lower
bound in explicit binary cells.

```
5 ((1+5n) length(v) + 90^(n−1))
```

This is a limitation of this compiler. No controller that replenishes
its copies or static program has been obtained. The finite decision
tree establishes neither Turing universality nor a Rule 30 halt signal.

## Replay

The two equal-size binary installations below each contain
326,763,163,665 bits. The first test uses address zero. The second
uses address two after a match or one after a miss. The terminal
texts are the four distinct single digits 0 through 3. The small
DAG used to run the example shares identical substrings of the
binary queue. It executes all five source rules including the low
commands. The table reports source sweeps and commands, with no
physical Rule 30 resource estimate.

| Seed | Stream | Tests on the live bank | Leaf | Sweeps | Commands |
| --- | --- | --- | --- | ---: | ---: |
| 01 | 0011 | 10 matches 0, 17 matches 2 | 0 | 166 | 43,008,577,600,591 |
| 01 | 0101 | 13 misses 0, 18 misses 1 | 3 | 166 | 43,008,756,381,655 |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_tree 0011
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_tree 0101
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_stream_tree
```

## Lean

Under `Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch`,
the files prefixed by `Rule30/BobbinLogicReturnCyclerTwinStream` contain
the following results.

| File suffix | Main statements |
| --- | --- |
| Gate, Test | `fired`, `response`, `swap` |
| Twist, Fan | `choose`, `chooseNext` |
| Shape | `inventory` |
| Tree | `continuous`, `readout`, `empties`, `loop` |
| Ink | `budget` |
