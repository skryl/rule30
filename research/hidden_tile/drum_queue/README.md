# A generated Queue head needs a relay to Drum

Consider a Fast Queue clock with either supported header. Let k
be a positive command index at or beyond the original tape length.
Suppose the current tape at command k is **1 followed by n bits**.
At the physical launch time T, any passing [Drum](../drum/README.md)
input edge lies strictly west of the **last** data tap on this tape.
This includes every placement, clock period, prior edge motion and
source program. The edge cannot test the generated head directly.

In particular let j be the physical site of the generated head.
[Drum.width](../../../Rule30/HiddenTileDrumQueue.lean) proves

~~~text
a(T) + 3n < j.
~~~

Suppose the edge keeps passing until T + d, and that replacing
the head at T changes the bit at a(T+d). Then **2d > 3n**.
[Drum.lag](../../../Rule30/HiddenTileDrumQueue.lean) allows arbitrary extra
changes east of the head and follows by an ordinary light cone.
This is a constraint on this receiver. A subsequent signal sent
through lower rays can still work.

## A short conflict with any tap

An input edge passing through time T has moved at most one site
east per tick. In right-moving coordinates it has therefore never
been west of its last ray a(T)−T. Each ray r at or below that
value must match the cold field at every earlier tick when its
western neighbor in the field is zero.

[Drum.Until.flip](../../../Rule30/HiddenTileDrumFlip.lean) applies if a
ray reverses after p ticks, at every starting time. For each of
13 initial positions and 91 possible residues of p the finite
certificate supplies a tick s < 39. At s and s+p both western
neighbors in the field are low and the two required values
agree. The actual ray cannot meet both requirements. Thus the
prelude has length less than p+39. For p = 16 or 32 the proof
gives p+32 instead.

## Applying the Queue clock

With strobe length P write M = P·8^k and N = M·8^n. The last
data tap is at index 3(k+n)+1 and reverses after 2N ticks.
The launch arithmetic gives T ≥ 2M + 4N. Indeed a word of
length n has Queue body at least (8^n−1)/2. The additional
leading one contributes 6, and the initial launch rank is at
most 8^k. Both M and N are positive multiples of eight.
If N ≥ 16, T exceeds 2N+39. The small case M = N = 8
uses the shorter conflict at p = 16.

[Drum.generated](../../../Rule30/HiddenTileDrumQueue.lean) packages the
bound for actual command paths. Each earlier tap lies at least
one more site east per index, giving the width statement.
The argument requires no periodic tail hypothesis beyond the
physical Drum interface and the Fast clock assumptions.
