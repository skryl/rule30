# A recurring byte of noncommuting instructions

Choose any byte before launch. Its low bit selects the first command,
then the second bit selects the second, and so on. After the eighth
command the same byte runs again on the updated register.

| Bit | New f | New g |
| --- | --- | --- |
| 0 | NOT f | NOT g |
| 1 | f | NOT (f XOR g) |

The two orders 01 and 10 always give opposite second outputs.
The [four-instruction controller](BANK_VOTE_EAST_RULER_PROGRAM_DRIVE.md)
allows eight choices per position. This construction allows two choices
at each of eight positions.

## Single orbit

For a register origin o, install g at o and f at o+1. The next 437
sites depend only on the program. Fill the remaining east with zeros.
The western half is arbitrary. In particular a blank west gives a
finite initial configuration on two fixed blank backgrounds.

Read a ray j at physical site j+t at tick t. Every 16 ticks the two
register rays have the indicated new state. One tick later the site
on ray o−1 XORs the OR of these new bits into its own value. Each
higher ray returns to its initial value after every 128 ticks.

The [Lean orbit proof](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveByte.lean)
covers every visit and both independent operand bits. The inductive
invariant gives a statement about every physical cell from the
register to the eastern tail. No reload or later choice of operand
is needed. Both the program size and the register size are fixed.

## Finding periodic controls

Write a column for the values of one ray at times 0 through 127.
If a and b are the two adjacent columns to the east, a new column c
must satisfy

```
c(t+1) = c(t) XOR (a(t) OR b(t)).
```

The 128-bit OR must have even weight. When it does, a prefix XOR
gives c with initial bit zero, and its complement is the other
choice. Start with a rightmost high on a blank background.

If the path so far has period p and c(p) differs from c(0), the
two descendants differ only by a simultaneous time shift of p.
Keep one and double the period. At every node, test every possible
phase. The [native search](../../../native/ruler_byte.cpp) composes
sixteen successive actions at every starting tick, including the
wrap from 127 to 0. A trial without the wrap produced spurious
candidates that failed physical replay. All final candidates pass
both the independent AVX replay and the kernel.

There are 36 cyclic classes of bytes. The
[certificate](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveByteCode.lean)
stores one controller per class. To initialize any other byte, shift
the controller by a multiple of 16 ticks to the requested phase and
attach the two fresh data cells. This preparation never consults f
or g. The search found width 437 sufficient. Minimality is open.

## Reproduce

~~~sh
make orbit_fast
g++ -O3 -std=c++17 native/ruler_byte.cpp -o /tmp/ruler_byte
python -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_byte --search /tmp/ruler_byte --rounds 3 --backend avx512
python -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_byte --search /tmp/ruler_byte --rounds 3 --backend avx2
python -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler_program_drive_byte
lake build Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveByte
~~~

Both backends recovered identical launch rows. In each run all 1,024
combinations of program and operands were sampled through 24 commands.
The simulator packs different test cases into disjoint light cones.
Each case has just one launch and no changes after tick zero.
