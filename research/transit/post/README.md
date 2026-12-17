# A delayed bit controls a subtraction of any width

A packet arrives at a register holding an independent binary word.
Its payload chooses between keeping the value and subtracting one.
The same packet format works for every width. A moving three-cell
signal finds the end of the borrow without being told where the first
one bit lies. The updated digits along the borrow are physical writes.
The remaining digits can be read in a reversible encoding at that
instant.

A second layout writes to a specified address. The answer immediately
controls a write on an independent word. Both layouts work with
finite patches on blank backgrounds and allow an arbitrary continuation
behind the packet. Each installation receives one independent packet.
They leave open a reusable receiver for successive independently
chosen operations on the updated register.

## An example

With a 12-bit word and delay 32, use the same memory patch for
either value of the payload. Numbers in the table are hexadecimal.
The crossing time counts from arrival.

| Old word | Payload 0 | Payload 1 | First one reached after |
|---:|---:|---:|---:|
| 35a | 35a | 359 | 2 ticks |
| 880 | 880 | 87f | 9 ticks |
| 800 | 800 | 7ff | 15 ticks |
| 000 | 000 | fff | Outside the word |

## Memory and arrival

Use right-moving coordinates j, meaning ordinary site j+t at tick t.
At coordinate 14 put a high marker. Prepare the memory to its left
using a finite phase k of that single marker on blanks. For each i,
look for its rightmost difference from the original after 2ⁱ ticks.
Use that address Jᵢ for digit i, starting at 13, 11 and 10. Increasing
the phase by 2ⁱ flips Jᵢ and fixes every cell to its right. This gives
an effective encoder for every finite raw word.

For even n at least four, put 2n−2 zeros after the marker, followed
by 1000 for operand zero or 0111 for operand one. Everything farther
right can vary freely. The marker first drops at tick n. Until then
the memory evolves exactly as if there were no packet. At tick n it
holds the requested word. A fixed initial memory patch works for all
delays n divisible by 2ᵐ for an m-bit word.

There is also a short operation at this arrival. Two ticks later
the first three stored bits A,B,C have become

    A' = A XOR (NOT payload)
    B' = B XOR payload
    C' = C XOR (A AND B).

The higher register takes its usual two idle steps. This short gate
and the longer subtraction are different readouts of the evolution.

## Reading the borrow

At tick n the three cells 15,16,17 hold the payload b, zero and one.
After another s ticks, s positive, inspect the cells at right-moving
coordinates 15−2s, 16−2s and 17−2s. In ordinary space the detector
moves left one site per tick.

Before the first nonzero memory pair the readings are b,b,NOT b.
At contact the third bit stays NOT b. At least one of the two
others equals it. The middle cell matches exactly when the first
one is on the right of the pair. The detector thus gives both the
time and the exact position of the first one. A register of zeros
through m bits can have its first one beyond that width. On a
completely blank incoming half-line the detector is silent forever.

A zero prefix on the sparse digits forces the whole intervening
interval to be blank. Thus the detector visits every low zero and
then the first one. At each digit J along this path the new value
is the old bit XOR b. The write occurs after 1 + floor((14−J)/2)
ticks from arrival.

Through the first hit, every cell strictly beyond the first one has
the same history for both payloads and all continuations. For fixed
time, varying the initial phase still complements digit i at a phase
difference 2ⁱ while preserving earlier digits. This gives a triangular
inverse on the unconsumed high word. The known low prefix through
the first one fills the other inputs to the inverse. The full reader
uses the crossings, this high word and the register width. Neither
the original data nor the payload is supplied to it. The
[arithmetic theorem](../../../Rule30/TransitPostBinary.lean) gives subtraction
modulo 2ᵐ, including wraparound.

## Writing a second register

Choose Jᵢ directly and clear the less significant digits. A packet
selected for its address parity reaches Jᵢ even when the old C there
is zero. The sender can still choose b independently of every part
of the memory preparation. A finite correction to the initial data
makes the next m contiguous cells to the left equal an arbitrary
word at the write. The compiler sets them from right to left since
each own-bit change propagates by XOR on that right-moving ray.

Call the first two cells of that word A and B. At contact Jᵢ holds
V = C XOR b. The next tick writes B XOR (A OR V) at Jᵢ−2. In
particular, when A is zero the freshly computed V controls the
second toggle for either value of B. This use of the answer needs
no readout or decoder in the loop.

## Verification

Import [TransitPostUse](../../../Rule30/TransitPostUse.lean). In
`Rule30.Transit.Post`, see `gate`, `timed`, `Signal.Code.contact`,
`Signal.Code.no_hit`, `Ripple.ripple`, `Ripple.restored`,
`Ripple.subtract`, `circuit.finite`, `circuit.independent` and
`circuit.gate`.

    make orbit_fast
    python3 -m research transit_post
    python3 -m unittest discover -s tests -p 'test_transit_post.py'

Python checks every input through eight digits. Native replay
checks every chosen address through digit eleven for both packet
values, including the detector, untouched high data and the second
write. All input corrections are computed before the run.
