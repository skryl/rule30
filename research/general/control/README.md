# Registers that change during a countdown

[Try three steps and an exit](https://rule30.computer/#circuits?demo=programs&mode=toffoli&word=B3&state=3)

Two circuits use the [zero test](../zero/README.md) as part of a longer run.
Both begin with a finite row on blank backgrounds.

## Four raw bits and an exit

```sh
python3 -m research toffoli_countdown 3 --data 0011 --verify
python3 -m research toffoli_countdown 3 --data 0011 --gate exit
python3 -m research toffoli_countdown --word + --data 0011
```

The first four bits, in increasing site order, are the target, a spare,
and two controls. The Toffoli instruction flips the target exactly when
both controls are high. The other three bits stay unchanged. Use the
body controller to apply the gate on each positive step and then leave
the word alone. Use the exit controller to hold on every positive step
and apply the gate once on reaching zero.

| Physical tick t | Body controller | Exit controller | Stop bit at t+13 |
| ---: | :---: | :---: | :---: |
| 0 | 0011 | 0011 | 0 |
| 3,072 | 1011 | 0011 | 0 |
| 6,144 | 0011 | 0011 | 0 |
| 9,216 | 1011 | 0011 | 0 |
| 12,288 | 1011 | 1011 | 1 |

The data occupy physical sites t through t+3. A count h needs
5,069 + 5,120h initial cells. After each positive step the **entire**
layout reappears for the next step, with the current data and a count
one smaller. The proof covers both controllers, all sixteen registers,
arbitrary positive counts and unrestricted exteriors.

A weighted program can set the count, too. Suppose it consists of n long
instructions, restores trit 1 and has a nonnegative delay h in beats.
The compiler puts 256 copies in the seed together with fixed padding.
After 18n warmup steps the original data are again in place, and h steps
remain. For `--word +` the warmup takes 110,592 ticks. A signed input
must have nonnegative final sum. The square compiler in Lean removes
that promise.

[ToffoliCountdown.lean](../../../Rule30/ToffoliCountdown.lean) also proves a
restriction on feedback. Changing only the four input bits and cells
to their left cannot change a later count at the same alignment. And
after one positive step any positive copy of this specific layout within
3,072 sites of the old start must be the decremented copy. There is no
increment at another nearby location in this code.

## Control the next operand

```sh
python3 -m research counter_program --initial 0 -- '.:+' '-:+' '+:'
python3 -m research counter_program --initial 1 -- '-:+' '+:'
```

An instruction like `-:+` subtracts the previous bit from an operand
of one. A plus adds the bit. A dot ignores it. Each operand is a word
over plus, minus and dot, valued by the number of pluses minus the
number of minuses. Both possible adjusted values must be nonnegative.

The new bit is 1 exactly when the adjusted value is positive. The
actual adjusted value also determines when the underlying rail finishes.
For a value v the arrival tick differs from the scheduled test by
36(v−1). With v greater than one a later instruction can already be
running at arrival.

All the future instructions appear on the initial row. Inverting the
known clock sequence from the last stage back to the first places them
in the required phases. The inversion uses the program widths and tick
schedule without consulting the control bits. For equal layouts one
trit change at tick zero can affect all later stages.

[CounterProgram.lean](../../../Rule30/CounterProgram.lean) proves the composition
and actual arrivals for arbitrary finite lists. Its `repeat_result`
also lets an outer countdown reuse a single copy of a finite program,
with input 1 on each positive entry and 0 on the last. That version
has an exponential stride bound. Its `nested_ready` allows the outer
count to be supplied by a weighted program.

These two circuits have different limits. In the first, the register
cannot feed back into its own counter. In the second, the result bit
controls another count but each operand is consumed. Reusing the body
restores its initial context. The last bit from one execution does not
serve as the next execution's entry bit.
