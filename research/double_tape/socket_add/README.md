# A signed unit transfer into a counter of arbitrary width

The geometric zero pulse empties an operand holding one. On the
same tick it adds a unit to an independent two-bit moving register.
A physical carry then drives a sequence of higher digits. The only
input to this transfer from the geometric counter is the actual
arrival of its marker.

Choose a countdown n, a nonnegative number k of high base-four
digits, and any b below M = 4^(k+1).
[install.run](../../../Rule30/DoubleTapeSocketAdd.lean) gives the following
observations for every checkpoint i from zero through n on one row.
Write h = 1 if i = n, otherwise 0.

| Observation | Result |
| --- | --- |
| Signed operand opens | 1 |
| Signed operand closes | 1−h |
| Counter opens | b |
| Counter closes | (b+h) mod M |
| Terminal raw bit | h AND [b=M−1] |

In complemented notation c = M−1−b, the counter receives a decrement
and the terminal bit is the joint-zero test h AND [c=0].
The incoming marker can be moved closer by a single clear. The same
body works with either choice and all distances.

## Physical transfer

At time t, ray j means site t+j. Positions 182 and 183 hold the
high and low bits of the raw low digit d. The signed pair occupies
184 and 185 in the same order. Rays 166 through 181 hold a helper
at the entrance to the collision.

| Tick from opening | Observation |
| --- | --- |
| 0 | Raw low digit d = b mod 4 |
| 24 | Signed operand is 1 |
| 5910 | Low digit still d, helpers equal 3210 packed low ray first |
| 5911 | Ray 200 is h |
| 5922 | Signed pair is 1−h, low pair is (d+h) mod 4 |
| 5923 | Ray 183 holds iff h, ray 181 holds iff the new low digit is zero |
| 5930 | Ray 166 is h AND [d=3], ray 167 is 1 |
| 5930+8k | Ray 166−16k is the terminal bit |

[Transfer.unit](../../../Rule30/DoubleTapeSocketUnit.lean) proves the two
simultaneous writes for arbitrary incoming values on all rays below
184. [Transfer.shorten](../../../Rule30/DoubleTapeSocketBranch.lean) compares
the physical trajectories that differ at one marker site. The entire
region below ray 182 is unchanged by the decision through tick 5922.
The next tick tests the numerical result. On initial low digits 0 and
3 the marker decision changes ray 181.

[Transfer.carry](../../../Rule30/DoubleTapeSocketCarry.lean) verifies all
128 cases of the helper collision, including arbitrary material in
the four higher cells of its cone. At tick 5930 all lower rays below
166 are still unaffected by the command. The command and its guard
feed the [base-four stages](../cascade/README.md) directly. The
upper digits there are stored complemented, least significant first.
The helper word is fixed across all data, commands and widths.

## The clocks and the load

The signed board has period P = 129280 on the upper rays without a
marker. Every P ticks until zero the raw low register actually
decrements modulo four. The longer checkpoint interval covers its
return as well as that of the complete prepared body. With
d = 18+16k use

    K = 4^floor(d/3) · 2^(d mod 3)
    T = P · K
    endpoint = 5521 + 116352 · K · n

The low pair and upper body open on their respective sample dates
again at each multiple of T through nT.
[Active.restore](../../../Rule30/DoubleTapeSocketRestore.lean) proves the
whole installation returns with one less geometric unit. The bound
T can be very large. A stationary selector on the lower half-line
continues operating every eleven ticks.

First place d = b mod 4 on rays 182 and 183. The
[inverse load](../../../Rule30/DoubleTapeSocketBody.lean) sets the next 16
lower bits to give the helper at tick 5910, then the next 16k bits
to give the upper digit body at tick 5930. This computation is
independent of n. The endpoint is placed last.

### Replay

```sh
lake build Rule30.DoubleTapeSocketAdd
python3 -B -m unittest discover -s tests -p 'test_double_tape_socket_add.py' -v
python3 -B -m research double_tape_socket_add 255 0 --high 4
python3 -B -m research double_tape_socket_add 255 1 --high 4
```

The first run transfers 255 to 256 with carries 11110. The second
opens and closes on 255 with carries 00000. The
[Python implementation](double_tape_socket_add.py) uses a sparse
endpoint and reconstructs the first operation on a full light cone.
Its inverse packs each ray's temporal trace into an integer and
computes the initial bit by parity. The tests include a sixteen-digit
carry, overflow and hit independence of all future digit openings.
The return across long intervals is a Lean proof.

The input and output digits use staggered dates. The positive
checkpoints are autonomous, and the first zero executes an actual
transfer. Returning with the changed counter and selecting a new
instruction remain open.
