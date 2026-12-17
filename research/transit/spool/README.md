# Spool, a programmable pair with reusable storage

A single pair of moving cells now executes an **arbitrary finite
sequence of controlled XORs and holds**. Every assignment of its two
data bits works. At the end of every command the next command reads
the literal result, and a strip of arbitrary finite length next to
the pair has returned to its starting contents.

The same pair can address two distant literal bits repeatedly. A
program selects a sequence of addresses. Changing one initial data
cell exchanges the two choices on every read. Rule 30 itself sends
the address, selects a bit, writes the answer and resets the wire,
output cell and both records before the next command. All of this
recurs on the original orbit.

The controller and reset region are finite. The addresses depend on
the program and the initial selector. There is no path here from the
fetched value back to the next instruction. Universality remains open.

## The instruction

Ray $j$ reads site $j+t$ at tick $t$. In these coordinates the
update is

    H(x)[j] = x[j] XOR (x[j+1] OR x[j+2]).

Place the program on rays at and above zero, A at −1, B at −2, and
k arbitrary cells immediately to the left of B. Both exteriors are
blank. Given n and k, the compiler computes a common sequence of
boundary times for all $2^n$ scripts. Time zero is the first boundary.
Between boundary i and the next boundary the command bit wᵢ gives

    A′ = A
    B′ = B XOR (A AND wᵢ)
    scratch′ = scratch.

The scratch guarantee applies to **all** assignments simultaneously.
Each program has a finite moving marker for each boundary. The marker
depends only on program cells. During the first pass it fires once, at
the specified boundary. Over the entire orbit every occurrence is at
the correct offset after an actual occurrence of the start marker, and
every such start gives all the prescribed markers.

The data and markers return together after a common period dividing
$2^{W+k+3}$, where W is the program width. Any other start in the
intervening time also executes the same commands on the data then
present. This statement allows intermediate changes between marked
boundaries. The marker lengths grow with the compiled program.

[Earlier instruction work](../instruction/README.md) gave arbitrary
selector scripts at different receivers, and pairs of full instructions
at one receiver. Here the command alphabet is smaller and the same
two cells can execute arbitrarily many commands.

## Reusing a distant pair of records

Take d to be any positive multiple of 256, set k to $2d+10$, and put
A high. At $j=-10-2d$ place the following eight cells in order of
increasing ray number, then $2d$ zeros up to the selector B.

    1 P 1 0 Q 0 0 1     00…00     B 1    program

P and Q are independent literal inputs. Choose an address sequence
$v_0,\ldots,v_n$. The script uses
$w_i=v_i\mathbin{\mathrm{XOR}}v_{i+1}$. With B initially equal to
$v_0$, boundary i displays $v_i$. With the opposite initial B it
displays the opposite address.

| Time after a marked boundary | Physical observation |
|---:|---|
| 0 | B is the running address. The wire is clear. |
| d | The eight cells are intact. Rays j+8 and j+9 contain B and 1. |
| d+5 | Ray j contains P for B=0 and Q for B=1. |
| Next boundary | The whole record and wire are restored. B contains the next address. |

Why does the answer fit inside every command? A single high B with
blank scratch sends a 1 two rays left each tick. No command restoring
every possible scratch string can finish while that 1 is inside the
protected region. Hence twice each command duration exceeds k and the
answer comes strictly before the next boundary.

The [main theorem](../../../Rule30/TransitSpool.lean) is
`Rule30.Transit.Spool.recurring`. It covers every command of every
pass starting at a multiple of the common period, with the same seed
and without interventions. [The lookup proof](../../../Rule30/TransitSpoolLookup.lean)
also applies at any launch with the required data layout.

## Building one timetable

1. Use the [relay schedule](../../watch_head/relay/README.md) to pass protected
   carry bits through ray zero at successive contacts. On the prepared
   reference row the adjacent rays −1 and +1 read 0 and 1 at each
   contact. Use the tick just after a contact as a candidate boundary.
   At every candidate, A is the complement of its prelaunch value.
2. A fresh phase choice flips the offset on B for the branch whose
   boundary A is high. It preserves the offset for the other branch,
   every scratch output and all earlier choices. This follows from
   the protected carry and the exact extent of the backward cones.
3. Label a candidate by the inactive offset and the complete scratch
   truth table over A, B and the k cells. One script needs at most
   $C=2(2^k)^{2^{k+2}}$ labels. Include all scripts together in a
   joint label with at most $C^{2^n}$ values.
4. At a candidate whose label has occurred q times before, use the
   fresh phase choice for each script to set its active offset to the
   parity of its first q commands. The label itself is unchanged.
   Among $n C^{2^n}+1$ candidates, one label occurs at least n+1
   times. Take its first n+1 occurrences. Equal inactive offsets cancel.
   Successive active offsets differ by the intended command bit. Equal
   scratch tables restore every scratch output.
5. Keep only the necessary finite prefix, and add one remote 1 outside
   its data cones to separate early markers. Start at the first selected
   boundary. Reversibility on a finite strip with a blank eastern tail
   makes every assignment of the data side possible at that boundary.
   This also proves the command law independently at each marker.

The compiler is effective and its bounds are extremely large.
[Phase choices](../../../Rule30/TransitSpoolChoices.lean),
[the table](../../../Rule30/TransitSpoolTable.lean),
[the arbitrary-input law](../../../Rule30/TransitSpoolMachine.lean) and
[exact markers](../../../Rule30/TransitSpoolSignal.lean) contain the main steps.

## Compact replays

```sh
python3 -m research transit_spool --script 1101 --bits 101
python3 -m research transit_spool --all --backend avx512
python3 -m unittest discover -s tests -p test_transit_spool.py
```

The first example gives the following raw readings.

| Tick | A | B | Scratch |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 |
| 8 | 1 | 1 | 1 |
| 16 | 1 | 0 | 1 |
| 24 | 1 | 0 | 1 |
| 32 | 1 | 1 | 1 |

The short programs are independent Z3 witnesses for four commands
and one scratch bit. Native replay checks all 16 scripts on all eight
inputs. A separate replay checks one remote read for all eight choices
of B, P and Q at each of d = 256, 512 and 2048. Another 24 diagnostic
runs flip the arriving address in flight. Only the unedited runs are
examples of autonomous execution. The proofs above cover arbitrary
lengths and repeated remote reads without relying on those witnesses.
