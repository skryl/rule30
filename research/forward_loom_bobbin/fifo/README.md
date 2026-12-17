# A bit input language for the full Bobbin source

Fix the cyclic tag rules from [Bobbin](../overview/README.md),

    (10000, 00100, 01000, 0, 00110).

Use X = 01000 as false, Y = 00100 as true, and give an arbitrary
string of these records one extra zero at the end. This restricted
input language retains the entire exhaustion problem for the fixed
five-rule table. All times here count ordinary source commands.

## A compiler that preserves every later command

For any binary tape w, start with three X records. Translate each
zero to X and each one to YX. End with X and a single zero. Write
N = 4 + |w| + #ones(w) for the total number of X/Y records. The
compiled tape has length 5N+1.

* At command 10N+5, each input zero is present as a zero, and
  each input one as a one followed by five zeros, in order.
  The command phase is zero.
* Each of the first |w| commands in the original run occurs in
  this expanded tape at exactly the same phase. The inserted
  groups of five zeros do not write. After reading a prefix x,
  the entire output so far is present, unmodified, behind the
  expanded suffix.
* Set L = 45 + 10|w| + 15#ones(w). From original command |w|
  onward, the **whole queue** in the compiled run at t+L equals
  the original queue at t, for every t ≥ |w|. This includes any
  later empty tail. For every k, the compiled run is empty at k
  iff k ≥ L and the original run is empty at k−L.

See [Compile](../../../Rule30/ForwardLoomBobbinCompile.lean) for the queue,
head and timing identities, and [Drive](../../../Rule30/ForwardLoomBobbinDrive.lean)
for exhaustion. The translation is a fixed substitution with fixed
ends. It never executes the input tape.

## The exact FIFO of one positions

At command t, keep the absolute positions of the ones in FIFO
order, reduced modulo five. Position zero means the first command
of a five-command block. Keep q = t + tape length modulo five.
One step removes a front residue r and appends the indicated
residues, using q before the step.

| r | Appended residues | Next q |
| --- | --- | --- |
| 0 | q | q |
| 1 | q+2 | q |
| 2 | q+1 | q |
| 3 | none | q+1 |
| 4 | q+2, q+3 | q |

Arithmetic is modulo five. [Pop](../../../Rule30/ForwardLoomBobbinPop.lean)
identifies the step in the raw tape, including the wait over any
leading zeros. If no ones remain, exhaustion occurs after exactly
the remaining tape length. [Fifo](../../../Rule30/ForwardLoomBobbinFifo.lean)
also groups consecutive steps into generations. Each generation
reads precisely the starting tape and retains its children in order.
Eventual exhaustion is equivalent to an empty list of one positions
at some generation boundary.

## The prefix count is written into the queue

On any string u of X/Y records with one extra zero, two generations
take exactly 10|u|+1 commands. The first generation maps X,Y to
residues 3,2. The second consumes 3 without writing and advances q.
At every Y in u it writes

    2 + number of earlier X records    (mod 5).

The final q is one plus the total number of X records modulo five.
For example YXXYXYY produces (2,4,0,0) and q = 4. Each earlier X
can change the residue of every later Y. This is an actual ordered
queue of future instructions. [Bits](../../../Rule30/ForwardLoomBobbinBits.lean)
proves the transduction. [Drive](../../../Rule30/ForwardLoomBobbinDrive.lean)
also gives an inverse. With at most 5m+4 records, one can prescribe
any m residues and the next write position.

## A growing family and a nonregular command trace

With **four** extra zeros, q = 4 persists. [Grow](../../../Rule30/ForwardLoomBobbinGrow.lean)
shows that after 3m generations each X contributes a single residue
1 and each Y contributes m copies of residue 1 followed by a 2, in
the order of the original input. The number of ones is exactly
|u| + m#Y(u). Every nonempty input in this family survives forever.

Take just Y followed by four zeros. Starting at command
9 + 15m(m+1)/2, the next three complete generated tapes are

    Y^m X,    Y^m P,    Y^m Z.

Here P = 10000 and Z = 00110. A high head at phase two occurs
exactly at 2 and at 7 + 15n(n+1)/2 for n ≥ 1. The dates begin

    2, 22, 52, 97, 157, 232, 322, 427, 547, 682.

For any two unary prefixes i < j, a common suffix k gives a high
phase-two event at i+k and none at j+k. Thus the unary language of
these dates is nonregular. This also holds for **YXXX followed
by one zero**, whose entire queue agrees from command 49 with the
first run starting at command 9. See [Triangle](../../../Rule30/ForwardLoomBobbinTriangle.lean),
[Unary](../../../Rule30/ForwardLoomBobbinUnary.lean) and
[UnaryBits](../../../Rule30/ForwardLoomBobbinUnaryBits.lean).

These results concern the fixed tag source. Nonregularity here
describes command dates in one infinite run. The [depth test](../depth/README.md) also proves
nonregularity of the input exhaustion language. No universal
computation or physical Rule 30 realization on these arbitrary
input tapes follows from the reduction.

## Replay

    python -m research forward_loom_bobbin_fifo 1001011
    python -m unittest discover -s tests -p test_forward_loom_bobbin_fifo.py

The replay reads binary 0 as X and 1 as Y. It also compiles the same
argument as a raw Bobbin tape and compares the literal queues.
