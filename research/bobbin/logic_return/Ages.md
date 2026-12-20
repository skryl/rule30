# A queue with one controller after the data

The earlier [12-sweep shift](Calls.md) places different control words
between the data bits. This design moves **all control to the end**.
A single controller can read and consume the first bit of an
arbitrarily long finite input in 81 sweeps. The same controller works
for every nonempty width and can choose between any two continuations.

## How positions are stored

Write `U = 030403` for six high residues of the five-rule Bobbin
source. Encode a zero by the digit 3 and a one by the digit 1.
Read those digits as a base-five number, least significant digit
first, and put that many copies of U before the terminal program.
For example `011` gives `3 + 5 + 25 = 33` copies.

```text
input     head        next bit          last bit       control
 011        U³           U⁵                U²⁵          program
             ↓            ↓                  ↓             ↓
  11       empty          U                 U⁵        continuation₀
```

The raw data grow exponentially with the width. Their only content
is a repeated block. No delimiters or address-specific controls
separate the digits. The digits are nonzero, so even a final zero is
unambiguous. [Lean checks uniqueness](../../../Rule30/BobbinLogicReturnCallsAgesQueue.lean)
and the exact sweep time on the ordinary binary source.

## Why the front bit can control the end

[Ages](../../../Rule30/BobbinLogicReturnCallsAges.lean) gives
two pairs of literal 81-sweep phase histories, called A and X.
On the branch for bit b, the leading digit turns A into X and
disappears. Under X **every five copies of U produce one U and
restore the same X**. Consequently every remaining digit loses
one power of five, and the exact same head-dependent signal reaches
the controller regardless of the intervening data.

Two short words convert the first six phases of X to the two
signals `001111` and `111111` from the [memory circuit](Calls.md)
and back to the required output phases. The selected payload
supplies all later phases. At the end of one sweep the exiting phase
must be the entering phase of the next. The output histories close
this loop at write cursor 3. No phases are supplied from outside the
installed source tape.

## A cyclic tag command

If n bits remain after the pop, appending a word of value a requires
another `5ⁿ · a` copies of U. For an input one, the selected
continuation can produce exactly these copies before the next
controller. For a zero it omits them. This still takes 81 sweeps.
The append program uses the original input width. Simply reading
and branching has no such dependency.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_ages --input 10110 --append 011
python -m research.bobbin.logic_return.bobbin_logic_return_ages --input 00110 --append 011
python -m unittest tests.python.bobbin.test_bobbin_logic_return_ages
lake build Rule30.BobbinLogicReturnCallsAgesQueue
```

| Input | Initial binary cells | Commands | Output | Copies of U |
|:---|---:|---:|:---|---:|
| `10110` | 419,990,223 | 5,097,683,693 | `0110011` | 21,033 |
| `00110` | 419,990,283 | 1,800,145,873 | `0110` | 408 |

The [replay](bobbin_logic_return_ages.py) applies the original binary
rules on a graph of repeated substrings. It verifies the write cursor,
every high residue and the exact number of repetitions in the output.
The data alone can be much larger than available storage.

## Remaining work

Preparing a continuation consumes the current controller. The
[two-stack design](../../../Rule30/BobbinLogicTailCode.lean) handles
the shifting append position by pushing bits onto a second stack
while popping the first. It has a
[conditional unbounded simulation theorem](../../../Rule30/BobbinLogicTailResult.lean).
A controller that regenerates itself for all required branches is
still missing. These are statements about the five-rule source.
No new intrinsic Rule 30 alarm follows from one pop.
