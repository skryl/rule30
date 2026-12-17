# Two writes and a programmable command

A station writes a bit, keeps it on the same right-moving ray, and
later addresses the same pair of data rays using a command from the
preceding station. The next station receives **any selected Boolean
function of the two writes**. The truth table can change at every
instruction. After the finite program, an infinite supply of XOR
with zero keeps using the last result.

On one ordinary Rule 30 orbit, the set of stations returning to
perform these operations together grows without bound. The return
mechanism restores the old records. The remaining problem is to
make the computation change the stored program or data at a future
return and keep the rest of the archive usable.

## Following one calculation

Ray `j` is at site `j+t` at tick `t`. In this frame the update is
`x[j] XOR (x[j+1] OR x[j+2])`. Successive launches are 22 ticks
apart and 36 rays apart. Their physical locations move 14 sites left
per launch. Each launch uses two data rays, `j-2` and `j-4`.

An instruction specifies a four-bit truth table `f` and a data bit
`d`. The input encoding places the complement of `d` on the first
ray. A bit `e` fixed by the truth table occupies the second. The
incoming command is `q`.

| Tick relative to launch | What the physical cells do |
|---|---|
| 0 | The pair contains `NOT d, e`. |
| 2 | The first ray is complemented. Call the written bit `D`. |
| 11 | The same two rays contain `D, e`. The incoming command appears on ray `j`. |
| 13 | The command complements the first member if zero, the second if one. The pair becomes `D XOR NOT q, E`, where `E = e XOR q`. |
| 22 | A new station launches with a control marker encoding the result. |
| 33 | Its command ray `j-36` reads `f(D, E XOR e)`. |
| 35 | That command chooses the next pair's write. |

The command stream thus obeys `q[k+1] = f[k](d[k], q[k])`. Bit
`2*d+q` of the hexadecimal truth table gives the output. Table 1 is
NOR, 6 is XOR, 8 is AND and E is OR. A table can also mask either
operand or reset the command.

For example, start with command zero and program `116081`. Read it
in pairs as NOR with one, XOR with zero, AND with one. The first
result is zero, and the remaining instructions carry zero forward.
In a separate test, changing the first literal write at tick two
makes the first NOR receive zero for both inputs. The result becomes
one and every subsequent choice reverses. Changing the second write
alone leaves this particular NOR output zero because its first input
is one.

## Why the command can be reused

[The code table](../../../Rule30/Quad/DuplexCode.lean) specifies the physical
words. A marker of 18 rays plus two control rays processes an adjacent
18-ray packet every eleven ticks. Two such steps form one instruction.
The first step restores the same two data rays with the literal first
write in place. The second moves the result to the next marker.
Three operations use an inverted encoding inside this marker. The next
eleven ticks remove the inversion before the command is used.

Both transitions are certified on 42-ray cones, including every
possible four-bit high continuation. Another check isolates the
two rays immediately below the first packet that a change at tick
two could reach. The rest follows from the light cone. The entire
lower half-line required for later instructions survives every
tested replacement.

An inverse scan prepares the lower rays from the end of the program
towards the front. The same preparation works for both incoming
commands. The left background has period 2,779. For a program of
length `L`, all sites below `-2779*(L+1)` agree with that fixed
absolute background. Every site above 19 is zero initially. The
program runs without boundary inputs, intervention or any stopping
deadline.

## Simultaneous returns

Choose the sparse stages

```text
A(0)   = 0
A(n+1) = A(n) + 2^(36 A(n) + 59)
T(n)   = 22 A(n)
B(n)   = -36 A(n).
```

At tick `T(m)` every location `B(i)` for `i ≤ m` is ready again.
The same first writes, second writes, receiver commands and subsequent
address selections recur together. The leading station adds another
record. This follows from a return of the entire upper half-line down
through `B(i)-40`. Each added ray costs at most a doubling of the
period. The chosen epochs are sufficient bounds and grow extremely
quickly.

[The sparse layout](../../../Rule30/Quad/DuplexLayout.lean) places an arbitrary
finite list of instructions and operands at those stages. XOR with zero
between successive records preserves the command. On every replay the
later record's incoming command is the earlier one's physical result.
The cost of this layout makes even short lists very large.

## What an intervention tests

The ordinary construction above has no edits. Separate diagnostic
theorems allow independent changes to three cells per collected record
in the same run.

* At tick two, change the first stored bit, the incoming control on
  its way to the station, or both.
* At tick thirteen, change the newly written second member.
* Every affected pair at the second write is retained at all later
  synchronized returns to that phase. Each receiving station reads
  the revised result and chooses its write accordingly. The newest
  result also runs through all remaining stages with their original
  operands.

Thus both writes can affect the command, in precisely the combinations
allowed by the selected truth table. The external changes in these
tests are evidence of dependence. They do not give the machine
autonomous control of an arbitrary memory update.

## Verification

[The Lean entry point](../../../Rule30/Quad/DuplexLayout.lean) imports the
construction in `Rule30.Quad.Duplex`. The main ordinary results are
`Machine.handoff`, `Machine.run`, `fixed_left`, `fixed_right`,
`output`, `forever`, `sweep`, `archive`, `recorded` and `chained`.
The diagnostic results include `Machine.response`, `Machine.resume`,
`retained`, `extended` and `carries_edits`. The local checks use
kernel computation. The infinite sequence and returns use induction.

[The independent replay](quad_duplex.py) samples physical Rule 30
windows. The program is a string of hexadecimal table digits, each
followed by one binary data digit.

```sh
python3 -m research quad_duplex 116081
python3 -m research quad_duplex 116081 --change store
python3 -m research quad_duplex 116081 --change rewrite
python3 -m research quad_duplex --return-check
python3 -m unittest discover -s tests -p test_quad_duplex.py
```

The optional long replay checks the 60-ray first record at seven phases
and again 1,048,576 ticks later. It also checks the distant stage 47,662,
which starts at tick 1,048,564. These particular launches are twelve
ticks apart. The general simultaneous epochs follow from the proof.

The circuit supports a nonlinear one-bit command over an arbitrarily
long finite input with indefinite reuse and an unbounded number of
returning records. There is no simulation of a universal source machine
or exact halting test for arbitrary programs here.
