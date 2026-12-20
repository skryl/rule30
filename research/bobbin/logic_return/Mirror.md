# Comparing two inputs and releasing a growing register

These results concern the original five-appendant binary Bobbin **source**. The
binary proofs include every consumed low bit. Transferring an arbitrary one of
these initial words to an ordinary Rule 30 orbit with a fixed physical alarm
remains a separate problem. No universality claim follows from these gates.

## Model

A sweep removes exactly the bits present at its start. Every high appends the
word for that command phase. The phases advance modulo five on lows as well.
At a sweep boundary, store the next write position `p` and the positions of
the remaining highs, each modulo five. In this representation one sweep acts
on the digits from left to right.

| Input digit | New digits | New write position |
|---|---|---|
| 0 | p | p |
| 1 | p+2 | p |
| 2 | p+1 | p |
| 3 | empty | p+1 |
| 4 | p+2, p+3 | p |

An empty digit list means that no highs remain. One more sweep exhausts any
remaining lows. [The FIFO proof](../../../Rule30/ForwardLoomBobbinFifo.lean)
connects these calculations to actual binary commands.

## Facing stacks

[Mirror](../../../Rule30/BobbinLogicTailMirror.lean) starts at write position
two. Each operand is framed separately. A zero becomes `10`, a one becomes
`11`, and a terminal `0` follows. Both stacks start with a final digit two.
Process the frame from the end back to the beginning. Substitute every existing
digit according to the corresponding column below. For a one, append `22`
to the left stack or prepend `222` to the right stack so the new markers face
each other.

| Digit | Left substitution | Right substitution |
|---|---|---|
| 0 | 220222 | |
| 2 | 222202 | 332333 |
| 3 | | 333323 |
| 4 | | 333233 |

The first sweep converts the facing markers to threes. The second consumes
them and advances the write position by zero, two, three or five. Equal bits
therefore expose both previous stacks with write position two. On a mismatch
the two possible orders lead to different permanent behaviors.

| Comparison | Intrinsic binary behavior |
|---|---|
| Left smaller | A whole-tape cycle, including the command phase |
| Equal | Exhaustion |
| Left greater | Unbounded tape length, with every remaining marker preserved |

The first distinction costs four sweeps per compared data bit. A proper
prefix is detected in two further sweeps. Equal words of length k take
4k+4 sweeps to remove all highs. The encodings are exponential in the depth
of the framed word. [Source](../../../Rule30/BobbinLogicTailMirrorSource.lean)
proves the comparison and [Raw](../../../Rule30/BobbinLogicTailMirrorRaw.lean)
proves the outcomes. The implementation compresses repeated binary subwords
in a directed acyclic graph and applies the five literal appendants.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror 011 010
```

## Writing and reading age

At position four with no digit three, every three sweeps transform each
digit d other than one into `1 d` and keep each one unchanged. After N such
rounds every marker carries N newly generated ones. Removing all ones recovers
the original marker list. This holds at every age by
[Retain](../../../Rule30/BobbinLogicTailMirrorRetain.lean).

Two suffixes can change the write position after this growth. Define the
substitution H(d) as r copies of three, one zero and 5−r copies of three,
where r = d+1 modulo five. One position-four sweep of H(d) emits d and
restores the write position. Applying H repeatedly supplies a countdown.

In [Release](../../../Rule30/BobbinLogicTailMirrorRelease.lean), either
suffix is empty or carries a single three under 3N−1 layers of H. With two
signals, the write position becomes one at age N. The next sweep turns the
generated ones into threes. The following sweep consumes them, adding N
to the position before reading each marker. For marker i, numbered from
one, the resulting digit modulo five is 3+iN for a zero or 2+iN for a two.
[Read](../../../Rule30/BobbinLogicTailMirrorRead.lean) proves the full
readout. With fewer signals, a nonempty list of these markers stays live.

All 32 Boolean predicates of the age modulo five have a
[verified marker list](../../../Rule30/BobbinLogicTailMirrorMask.lean).
Mask m accepts age N if bit N mod 5 of m is set. At a positive multiple of
five, a separate [payload code](../../../Rule30/BobbinLogicTailMirrorLaunch.lean)
can resume any given binary source state, up to its exact FIFO representation.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_release 30 2 1 1
```

## Independent expiry dates

In [Race](../../../Rule30/BobbinLogicTailMirrorRace.lean), the two input
suffixes can have **different** countdown lengths. Choose each positive
age independently. The left script is `3333` and the right script is
`2222323322122232`. For a script D and age N, append a three to H(D)
and place this whole word under 3N−1 further layers of H.

The first expiry occurs at age min(x,y). At that sweep the memory contains
the newly grown one-runs. There are two possible continuations.

* If x and y differ, the earlier signal changes the phase seen by the
  unexpired signal. By the next sweep, the remaining timer digits belong
  to the live position-four alphabet. They cannot fire again.
  [Suppression](../../../Rule30/BobbinLogicTailMirrorRaceStop.lean) checks
  both orders and proves survival on any nonempty marker list.
* On coincidence, the two scripts leave the register at position one.
  The [reader](../../../Rule30/BobbinLogicTailMirrorRaceRead.lean)
  accounts for the exact suffix `122323323` after the next sweep.
  [RaceMask](../../../Rule30/BobbinLogicTailMirrorRaceMask.lean) provides
  32 marker lists with exhaustion exactly when x=y and the chosen bit of
  the common age is set. [RaceProgram](../../../Rule30/BobbinLogicTailMirrorRaceProgram.lean)
  instead launches any supplied source state four sweeps after coincidence
  at a multiple of five. Its marker prefix depends only on the desired
  state. Each suffix depends only on its own age.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race 30 2 2
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race 30 2 7
```

Both runs generate the same age-two register. The first exhausts after
6,642,393 binary commands. The second enters the permanent live alphabet at
sweep seven. The Python runner checks the write position and alphabet directly
on the compressed binary orbit.

The Lean APIs use zero-based delay parameters n for positive ages n+1.
The command-line examples use positive ages throughout. Both countdowns
consume exponential space in their selected ages. The constructions show
how a signal can rewrite a pending signal and select a continuation. They
still consume the timers, and no unbounded regeneration of this controller
has been established.

## A later clock reads a computed delay

A first command can now leave another independently programmed clock active.
[Pending](../../../Rule30/BobbinLogicTailMirrorPending.lean) replaces the
right script with `22223303232000` and keeps an arbitrary later timer at the
end. During execution of the first command that timer sees positions
`1,1,0,4,3`. These five sweeps remove just one layer of H. Every still
pending digit is restored.

| Boundary | Effect |
|---|---|
| Before either expiry | Each sweep removes one layer of H |
| Coincidence at grown age N | The read operation begins |
| Five sweeps later | The chosen continuation precedes the timer with 3N+1 layers removed in total |
| Missed coincidence | Both outstanding signals become inert |
| Last timer expires before either input signal | Both other signals become inert, given three sweeps of clearance |

[Restoration](../../../Rule30/BobbinLogicTailMirrorPendingLaunch.lean)
holds for an arbitrary successor prefix and timer suffix. The
[miss](../../../Rule30/BobbinLogicTailMirrorPendingStop.lean) and
[early](../../../Rule30/BobbinLogicTailMirrorPendingEarly.lean) proofs cover
the two distinct suppression mechanisms.

### Checking a sum on the same binary run

[Add](../../../Rule30/BobbinLogicTailMirrorPendingAdd.lean) uses the live
timer to carry h through a comparison of n and a check copy m. The first
command installs a fresh clock for k. Subtracting the time already spent
from the pending timer leaves h−n for comparison to k. The encoding separates
the early cases by at least three sweeps. For every four natural numbers
and every chosen continuation, the source exhausts exactly when all three
conditions hold.

1. The first inputs agree, n = m.
2. The second check succeeds, n + k = h.
3. The continuation itself exhausts.

[The binary theorem](../../../Rule30/BobbinLogicTailMirrorPendingBinary.lean)
gives separate fields for k with its continuation, n, m and h. No inequality
promise is needed. When both checks succeed, the exact FIFO state of the
chosen continuation appears after 15n+15k+29 sweeps. The command-line runner
uses m=n unless a separate copy is supplied.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending 1 2 3
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending 1 2 2
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending 1 2 3 --m 0
```

The first exhausts on sweep 75 with the empty continuation. The other
two enter a permanently live alphabet. This calculation reuses the
pending data through one instruction. The chosen continuation and the
clock for k still come from the initial encoding.

## A reusable register and a two-input branch

[Latch](../../../Rule30/BobbinLogicTailMirrorLatch.lean) encodes false by
`441` and true by `12124`. The sequence of three phases entering either
marker is `103`, and the outgoing phases are `134`. The marker's own
descendants supply the new bit.

| At entry | After phase 1 | After phase 0 | After phase 3 |
|---|---|---|---|
| 441 | 34343 | 3440 | 12124 |
| 12124 | 323234 | 2301 | 441 |

[Array](../../../Rule30/BobbinLogicTailMirrorLatchArray.lean) joins any
number of registers with programmed controllers in the gaps. Only those
controllers know the number of returns. [Return](../../../Rule30/BobbinLogicTailMirrorLatchReturn.lean)
identifies the marker and each gap's descendants at **every** intermediate
return. The same remaining controls work if a register is replaced at that
point. The actual computation runs without edits.

After the last selected return, two complementary copies of a bit can
drive the [five-sweep writer](../../../Rule30/BobbinLogicTailMirrorLatchWrite.lean).
The first signal shifts the phase of a word from `00220` to `10220` when
the stored bit is true. The other signal equalizes the phase afterward.
For each letter, the writer emits one digit on its selected branch and
nothing on the other. This lets the writer print a different tape on each
branch, including multiple copies of the live value.

The [two-input circuit](../../../Rule30/BobbinLogicTailMirrorLatchGate.lean)
uses four registers in the order A, B, B, A. Each undergoes n toggles.
The first pair is then read with direct polarity and the other two with
inverse polarity. A true signal is one digit three and a false signal is
empty. The four signals surround a fixed word of the chosen gate. Their
total pressure is always two. The phase entering the middle word in the
first sweep is the number of true inputs. This selects its translation,
which the following phases turn into a single high for true or none for
false. [Logic](../../../Rule30/BobbinLogicTailMirrorLatchLogic.lean) proves
AND, NAND, XOR and NOR.

| Sweep boundary | Source event |
|---|---|
| 3i for 0 ≤ i ≤ n | All markers have toggled i times |
| 3n+11 | The four signals flank the gate word |
| 3n+28 | A true result is a high at residue two |
| 3n+44 | The selected arbitrary successor state is active |

[Dispatch](../../../Rule30/BobbinLogicTailMirrorLatchDispatch.lean) reads
the result and consumes its returned copy. [Source](../../../Rule30/BobbinLogicTailMirrorLatchSource.lean)
checks the entire binary trajectory, including the terminal test that
exhausts for true and runs forever for false.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch 2 nand 0 1
```

The example starts with 212,927,646 bits. The compressed binary run reads
a stored true result and reaches the exhaustible state on sweep 50. The
two input values appear in exactly four marker positions. The controls
depend on the chosen instruction, return count and continuations.
This demonstrates physical reuse of the marker words in the source.
The controller still needs the return count in advance.

## Many commands, one unary register

[Counter](../../../Rule30/BobbinLogicTailMirrorLatchCounter.lean) stores a
natural number n as n ones followed by one zero, using the high-position
digits above. One command is a pair of register markers, one on either side
of the population. A false command leaves the population intact. A true
command adds two ones.

Each command takes 20 sweeps. The first 12 read the two markers with
opposite polarity while the population waits. The next eight let the two
signals select one of the following phase histories. The same two fixed
gap words steer all counts.

| Command | History entering the population | Each old one | Terminal zero |
|---|---|---|---|
| False | `00000104` | `1` | `0` |
| True | `43014444` | `1` | `110` |

[Instruction](../../../Rule30/BobbinLogicTailMirrorLatchInstruction.lean)
proves that each later marker returns to its original value through the
earlier commands. The raw data layout for three commands is shown below,
omitting the intervening controls.

```text
 third    second    first     counter    first    second    third
   C        B         A       1 ... 1 0    A        B        C
```

[Stream](../../../Rule30/BobbinLogicTailMirrorLatchStream.lean) handles
arbitrary finite command lists. At every split into u followed by v,
[Prefix](../../../Rule30/BobbinLogicTailMirrorLatchPrefix.lean) identifies
exactly n + 2·ones(u) ones in the register, and the still unread copies of
v in their original marker form. The gap controls depend on their position.
No timing or branching calculation happens outside the binary run.

[Meter](../../../Rule30/BobbinLogicTailMirrorLatchMeter.lean) transfers
the population to the write phase. With a terminal word of at most six
digits, [Mask](../../../Rule30/BobbinLogicTailMirrorLatchMask.lean) proves
exhaustion for any selected subset of final residues modulo five.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_counter 3 0101 --mask 4
```

The register grows from three to seven on this run. Bit two of the mask is
set, so the queue exhausts. The shared register has no numerical bound.
Each finite installation still fixes the number of commands it can execute.

## A reusable carry and conditional growth

[Carry](../../../Rule30/BobbinLogicTailMirrorCarry.lean) puts one low bit
after an unbounded unary population. The high-position word for a bank
(n,b) is n copies of `1`, followed by `2` for b=0 or `0` for b=1.
With an even initial population, repeated carries represent ordinary
binary increments of n+b, keeping the higher part in unary.

| Command | Sweeps | New population | New bit |
|---|---:|---:|---:|
| C | 31 | n + 2b | 1−b |
| G | 3 | n + 1 | b |
| H | 2 | n | b |
| Load c, written as 0 or 1 | 9 | n + 1 + b | c |

The same 31 entering phases perform both cases of C. Every old `1`
returns as `1`. The terminal `2` becomes `0`, and the terminal `0`
becomes `112`. Thus the previous low bit physically supplies any extra
population, then leaves its replacement available to the next command.

```text
       start      C         C          C
(n,b)  (2,0)   →  (2,1)  →  (4,0)   →  (4,1)
word   112        110       11112      11110
value    2          3         4          5
```

[Board](../../../Rule30/BobbinLogicTailMirrorCarryBoard.lean) compiles
each command as two control words around the same bank. The compiler needs
the opcode and its starting sweep. The control words are independent of
the running state. [Prefix](../../../Rule30/BobbinLogicTailMirrorCarryPrefix.lean)
shows exactly which bank is present at every prefix and that the remaining
controls would work from any bank at that point.

[Drive](../../../Rule30/BobbinLogicTailMirrorCarryDrive.lean) makes the
computed bit select ongoing behavior. One 24-sweep release leaves n+1
ones and, only when b is set, a zero. Every three sweeps thereafter that
zero emits one additional one and renews itself. No instructions remain.
At all beat numbers k the original binary source has n+1+kb unary highs,
plus the conditional zero. Both possibilities run forever.

[Weight](../../../Rule30/BobbinLogicTailMirrorCarryWeight.lean) optionally
adds a single timer, independent of the state. It waits k whole beats.
The final read includes one further beat, so the value measured is

```text
n + 1 + (k + 1) b
```

[Mask](../../../Rule30/BobbinLogicTailMirrorCarryMask.lean) gives a
terminal word for every subset of the five residues. Exhaustion of the
binary queue is equivalent to membership in that subset. For example,
start with bank (0,a), load b, and wait one beat. The measured value
is 2+a+2b. Mask 1 accepts residue zero, so the queue empties exactly
when both bits were set. All command execution, growth and terminal tests
take place in a single unedited binary run.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_carry 2 0 CCC
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_carry 0 1 C1 --beats 6
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_carry 0 1 1 --beats 1 --mask 1
```

The second command samples a free-running generator. A sample leaves its
future unchanged. The third installs a physical timer in the source tape
and executes 751,672,420 binary commands through exhaustion. The carry
itself needs externally compiled finite phase controls. An autonomous
generator that renews those controls and a transfer of this whole source
language to ordinary Rule 30 both remain open.

## The low digit can launch either continuation

A register at the start of these instructions is the high-position word
`1^n t(b)`. Its low marker is `t(0)=2` or `t(1)=0`. The same suffix can be
used for all n and both stored bits. Three terminating instructions use
[Gate](../../../Rule30/BobbinLogicTailMirrorCarryGate.lean) after any
compiled finite sequence of carry, grow, hold and load operations.

| Terminal instruction | When the binary source exhausts |
|---|---|
| Clear | b is zero |
| Set | b is one |
| Zero | n and b are both zero |

[Halt](../../../Rule30/BobbinLogicTailMirrorCarryHalt.lean) proves these
criteria in both directions. [Launch](../../../Rule30/BobbinLogicTailMirrorCarryLaunch.lean)
also accepts a row of m zero digits. If b is zero the source exhausts.
Otherwise its m+1 live markers renew themselves every three sweeps, each
writing a fresh high on every return. A different
[output word](../../../Rule30/BobbinLogicTailMirrorCarryCall.lean)
gives the [one-way call](../../../Rule30/BobbinLogicTailMirrorCarryCallBranch.lean).
The clear branch exhausts. The set branch arrives after 28 sweeps at
cursor four with `1^(n+2) 2 V`, for any chosen continuation V.

The [two-way call](../../../Rule30/BobbinLogicTailMirrorCarrySelectJump.lean)
is shorter. Choose two complete next states, each comprising a write
position and a high-position word. Install their common script once.
Here the left number denotes the cursor.

```text
0   1^n t(b) script((q0,W0),(q1,W1))
                  |
              9 sweeps
                  |
qb  1^n Wb
```

Five sweeps turn the low marker into one of two views of the same script.
Their high positions differ by a uniform shift of one. During the next
four sweeps [decoder packets](../../../Rule30/BobbinLogicTailMirrorCarrySelect.lean)
emit one literal digit on their designated branch and nothing on the other.
[Two tuning words](../../../Rule30/BobbinLogicTailMirrorCarrySelectCursor.lean)
set the exit cursors independently. The caller can therefore install a
new low digit and new instructions immediately after the same unary data.

[Size](../../../Rule30/BobbinLogicTailMirrorCarrySelectSize.lean) bounds
the script by `9300 + 1170 (|W0| + |W1|)` highs. Each high costs five
input bits. These costs are independent of n. This is a bound for one
instruction with its two literal successors. Repeated compilation can
still give a large finite tree of successor words.

### Why a second visible run needs care

[Pair](../../../Rule30/BobbinLogicTailMirrorCarrySelectPair.lean) appends
`2^m` after the script. After the call its length is unchanged, with
each digit now `qb+2` modulo five. At cursor zero this provides two
separately measurable run lengths at matched sweep boundaries. However
[Cut](../../../Rule30/BobbinLogicTailMirrorCarrySelectCut.lean) proves
that consuming the old prefix `1^n` in a partial sweep appends `2^n`
after the terminal run. Thus future exhaustion on a word of the form
`1^n V 2^m` at cursor zero depends only on V and n+m. This layout alone
cannot test the two counts independently.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select 4 1 3
```

## An array of independently testable registers

[Ports](../../../Rule30/BobbinLogicTailMirrorCarryPorts.lean) puts the
other registers *inside* the script as runs of digit zero. Each is between
two commands that return the decoder to its working phase. The two
possible nine-sweep histories at a register are `000002114` and
`000013024`. Each preserves every zero individually, regardless of the
register length. The commands on either side can produce different
output words. The low digit controls all gaps simultaneously.

```text
0   1^n t(b)   script     0^m   script     0^k   script
                         9 sweeps
qb  1^n         Xb        0^m    Yb        0^k    Zb
```

[Bank](../../../Rule30/BobbinLogicTailMirrorCarryPortsBank.lean) proves
this for any finite number of additional registers, including empty ones.
In the two-register case the chosen outputs can independently increment
either count, write a new low digit and install fresh commands on both sides
of the second register.

[Test](../../../Rule30/BobbinLogicTailMirrorCarryPortsTest.lean) makes the
separate register lengths observable by actual source exhaustion. Choose
two masks with one bit per register. The first nine sweeps install the
commands for the selected mask. The next 38 erase every unselected high
and turn every selected one into a single digit zero. The write cursor
is zero again. A nonempty result stays live forever. An empty result
exhausts after any remaining low bits have been consumed.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ports 0 100 011 0 3 7
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ports 1 100 011 0 3 7
```

The first run selects the empty first register and exhausts. The second
selects the last two, retains ten highs and continues forever. The same
controller serves both inputs. The replay compresses shared subwords of
the 551,951,770-bit source and applies the five binary appendants.
The mask test consumes the commands and combines the selected registers.
Obtaining fresh instructions indefinitely from a finite seed and realizing
the computation with an intrinsic alarm on one Rule 30 orbit remain open.

## Keeping and launching an arbitrary binary word

A [five-sweep decoder](../../../Rule30/BobbinLogicTailMirrorCarryRibbon.lean)
after the same five-sweep read handles an entire binary word in one gap.
Represent its two letters by the high positions 0 and 2. The histories
`0000001040` and `0000100040` return **both letters** individually, so
the raw word survives the call unchanged. There are no separators
between its bits. One other [phase pair](../../../Rule30/BobbinLogicTailMirrorCarryRibbonData.lean)
retains the word when the selector is clear and rewrites every 0 as
`02` and every 2 as `0` when set. This is one Fibonacci substitution.
The [ten-sweep theorem](../../../Rule30/BobbinLogicTailMirrorCarryRibbonRun.lean)
handles any finite mixture of literal words, substitution targets and
two-way commands.

[Boot](../../../Rule30/BobbinLogicTailMirrorCarryRibbonBoot.lean) puts
one arbitrary source state between two fixed control words. Encode each
high position d as k copies of digit two, a zero and 5−k more twos,
where k is d−3 modulo five. Append 5 to 9 twos to select the next write
cursor. The program occupies 6 digits per high plus that short trailer.
The control words stay fixed across all stored programs.

| Sweep | Clear selector | Set selector |
|---|---|---|
| 10 | Cursor zero, original code | Cursor two, original code |
| 11 | Digit two becomes one | Digit zero becomes two and two becomes three |
| 12 | Cursor zero, original code | Requested source state |
| Later | Same code every two sweeps | Continues executing that source state |

Both branches run the same five binary appendants. On the active branch
each three shifts the write cursor by one, and the surviving two in
each packet writes exactly d. The trailer sets the requested final
cursor. For any binary input w the equipped source exhausts exactly
when the selector is set and the original run on w exhausts. The
loader restores the state of high positions and write cursor, so two
equivalent binary inputs can have different amounts of low padding.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ribbon 0 10101101
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ribbon 1 10101101
```

This example uses 27,325 input bits. The set path recovers write cursor
3 and high positions `0 2 4 0 2` after 136,862 binary commands. The
idle loop stores the data indefinitely. The active path spends the
loader, so this result leaves repeated autonomous dispatch open.

## Arithmetic on a shared binary word

Count the zeros and twos in the stored high-position word as x and y.
Their arrangement is arbitrary. [Three source substitutions](../../../Rule30/BobbinLogicTailMirrorCarryRibbonScale.lean)
operate on the actual digits. Their effects on counts follow by addition.

| Instruction | Image of 0 | Image of 2 | New counts | Sweeps |
|---|---|---|---|---|
| s | 2 | 0 | (y, x) | 3 |
| a | 0 | 02 | (x+y, y) | 5 |
| m | 0202 | 020 | (2x+2y, 2x+y) | 61 |

The determinant of m is −2, which supplies the missing scale factors
modulo five. [Linear](../../../Rule30/BobbinLogicTailMirrorCarryRibbonLinear.lean)
compiles all 480 invertible two-by-two matrices over the five residues.
For any a,b,c,d with ad different from bc modulo five, the resulting
counts are congruent to (ax+by, cx+dy). The words still encode ordinary
nonnegative counts. The modular inverse of an instruction need only
restore those residues, so the tape length may grow.

[Apply](../../../Rule30/BobbinLogicTailMirrorCarryRibbonApply.lean) lets
the low selector choose either of two programs on this one operand.
The selected substitution sequence takes 12 setup sweeps plus the sum
of the table costs. At its endpoint a chosen continuation follows the
rewritten data. For example, the CLI below uses binary letters 0 and 1
for high positions 0 and 2. The input counts (3,2) become (10,8).

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_linear 1 00101 s m
```

A separate 80-sweep operation accepts five copies of each input digit.
It replaces each group `00000` by `00` and each `22222` by `0`,
in any group order. This contracts the word into one weighted count
2x+y, where x and y now count groups. Keeping those two counts
distinguishable through a joint contraction is an open target. All
three substitution instructions and the grouped operation use finite
timing words installed before the run.

## A returning seed prints new age markers

A cell of age a is a run of a zeros followed by one 1 in the sequence
of high positions. Under the nine entering phases `010044404`, an
individual 0 stays 0, and 1 becomes 01. Both pass all nine phases
unchanged. At the right end, the same 17 positions
`21343344104141012` return with a fresh `001` immediately before them.
The outgoing phases there are `340421244`.

[Printer](../../../Rule30/BobbinLogicTailMirrorCarryRibbonPrinter.lean)
proves this for any list of ages. Each pass advances every old age by
one and appends a new age 2. After n passes the original cells have
gained n, followed by n new cells of ages n+1 down to 2 and the
original seed. [PrinterRun](../../../Rule30/BobbinLogicTailMirrorCarryRibbonPrinterRun.lean)
proves every intermediate nine-sweep boundary on **one binary input**.
The final cursor and following word can be chosen in advance.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_printer 3 0 4
```

The example starts with ages [0,4] and ends with [3,7,4,3,2] plus the
seed after 624,889 binary commands. The timing word after the seed
depends on the number of passes and the continuation. It is independent
of the ages. An unbounded printer would need to regenerate that timing
as well, for instance by sending the outgoing phases back to
`100444040` on every pass. The current construction leaves this open.
