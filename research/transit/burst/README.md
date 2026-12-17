# Two ticks to write the operands of the next operation

A four-bit Rule 30 gate controls an unbounded register. A command is
issued every 128 ticks. It writes **all four next operands in the
first two ticks**. At the next operation those four literal cells
hold the answers. During a carry, the same scan also writes the first
high memory digit by tick two. That fifth write returns literally
at the next operation and determines whether the next carry stops.

These are recurrent physical writes on one autonomous orbit. The
controller has an eight-operation cycle. High digits control where
a scan ends, but cannot choose the next low instruction. The register
supports conditional increment and hold. This leaves general
unbounded computation and a halting test open.

## The gate

Ray j is cell j+t at tick t. Read D, E, Q, V on rays 3, 2, 1, 0.
The program occupies rays 4 through 200. Its phase S is the
complement of ray 5. V is the active-low parity of the register N,
whose high part is H = floor(N/2).

    R = D AND (E == Q)

    D′ = D XOR S
    E′ = E XOR NOT D
    Q′ = Q XOR (NOT S AND (D == E))
    V′ = V XOR R

    S′ = NOT S
    N′ = N + R

The first four assignments are the actual two-tick writes. At tick
128, the program is in phase S′. The proof of retention allows any
tape below V. It also proves that **any** replacement of the four
cells at tick two would return unchanged at tick 128. This gives
a causal test. When D′ is one, changing just Q′ at tick two reverses
the next V result at tick 130. The test is separate from the
autonomous execution.

## A write that decides the next scan

Consider S,D,E,Q = 0,1,1,1 and N = 7. The first command changes N
to 8. Its pulse starts at Q, crosses V, and reaches high digits on
rays −3, −5, −6. The digit on −6 stops it. The first high digit B
on −3 is written at tick two. The next operation uses the new zero
in Q and suppresses the command. The next high scan reads the one
written to B and stops there.

| Tick | D E Q V | Raw B | Event |
| ---: | :---: | ---: | --- |
| 0 | 1 1 1 0 | 0 | First carry starts |
| 2 | 1 1 0 1 | 1 | Five writes ready, pulse passes B |
| 128 | 1 1 0 1 | 1 | All five writes are present |
| 640 | 1 1 1 1 | 0 | N changes from 8 to 9 |
| 1,024 | 1 1 1 0 | 1 | Second carry starts |
| 1,026 | 1 1 0 1 | 0 | B stops the pulse, five new writes ready |

Between these observations B can change. At every gate its value
XOR a bit from a fixed 32-entry table recovers H modulo two. The
table is for the decoder. Rule 30 has no external input.

On a rising V write, D = 1, E = Q and V = 0. There are two
possible physical paths for the [scan](../../watch_head/contact/README.md).

| E = Q | Pulse source | V crossing write | First high address | First high write |
| ---: | --- | ---: | ---: | ---: |
| 0 | D on ray 3 | tick 2 | −1 | tick 2 |
| 1 | Q on ray 1 | tick 1 | −3 | tick 2 |

In both cases the first high address is four rays from the source.
At gate times a one at that source followed by three zeros toward
the left occurs **exactly** on rising commands. The source can be
held fixed throughout a run. Equivalently, the detector may use
Q when both D and E are one and D otherwise. A finite check of the
197 program cells recognizes gate times on every row of the run.

The active-low B is complemented at its crossing. A one in the new
B means the pulse passes on to the next high digit. The same B
returns as the input of the next carry, 1,024 ticks later. A one
then means stop. This finite feedback law holds with arbitrary
tape beyond B. In a separate diagnostic proof, flipping B at any
tick from 2 through 1,024 reverses the next stop decision and
preserves the pulse reaching B.

## Repetition and unbounded memory

Each controller orbit has two increments per eight commands.
Starting at a rise, the delay to the other increment is 1, 5, 7
or 3 commands for S,E = 00, 01, 10 or 11 respectively. The other
increment lowers V. The next rise restores the original low
operands and increments H once.

Choose any four independent inputs S,D,E,Q and any natural N.
Set V from N. Find the first rise by following at most seven
controller steps and call the delay w. Form the rising port and
its program with a blank tail left of its source. Run for

    1024 H + 128 (8 − w)

ticks in the moving frame to obtain the finite initial patch.
Both backgrounds are zero. Each operation takes the **whole row**
to the encoding of its successor. H can be recovered to any
requested precision from the current gate row without knowing
the number of operations.

At a rise the entire row equals the rising source at launch H+1.
The high scan visits digit i exactly when 2ⁱ divides H+1. It writes
each visited digit in active-low form, stopping at the first
logical zero. All higher digits survive. Its write at digit i
becomes the next probe there after 1,024 · 2ⁱ ticks. The clock
and reach proofs exclude earlier visits at any intervening gate,
including the gates on which a high pulse is suppressed.

## Verification

Import [TransitBurstFeedback](../../../Rule30/TransitBurstFeedback.lean).
In `Rule30.Transit.Burst`, see `gate`, `retained`, `Port.Live.resume`,
`State.trajectory`, `State.reload`, `State.finite`, `current`, `unique`,
`Cache.Ready.crossing`, `Cache.Ready.again`, `State.launch_test`,
`State.access`, `State.branch`, `State.memory` and `State.next_visit`.
The edit tests are `Port.Live.diagnostic_q` and `diagnostic`.

The [program constants](../../../Rule30/TransitBurstData.lean) are checked
by the Lean kernel for all 32 port values and both high parities.
The [replay](transit_burst.py) regenerates the table from the rising
orbits. AVX-512 replay checked 64 eight-operation runs and all four
rising inputs for 40 operations each. The native tests also compare
complete finite rows for all 32 starting ports at H = 1.

```sh
make orbit_fast
python3 -m research transit_burst
python3 -m unittest discover -s tests -p 'test_transit_burst.py'
```
