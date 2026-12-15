# A stationary oscillator for true empty tape

The [compact Watch version](FORWARD_LOOM_SPARK_SHORT.md) proves
that every silent input in this family settles into the same
four-command cycle. Two commands in each cycle write new bits.

Import `Rule30.ForwardLoomSparkSimulation`. In namespace
`Rule30.ForwardLoom.Spark.Source`, `correct` says that the stationary
site 2 loses a high exactly when the cyclic tag tape eventually
empties, on the promise below. A loss means high eleven ticks ago
and low now. It needs neither a supplied tick nor a phase. One
tick after the first loss, the first spatial 0011 appears on
sites −2 through 1. A negative keeps exact least period 11 forever.

## The actual tape computation

Take the program (10, ε, ε, 01) at phase zero and put U = 10,
V = 01. For k ≥ 1 the inputs are U^m V^(6k−m) of length 12k
with 3k ≤ m ≤ 4k. In the Lean statements k = n+1 and m = 3k+j.

| Input | Source | Site 2 |
| --- | --- | --- |
| m = 4k | First empty at I = 24k − 4 popcount(k) | First missing high at 314 + 209T |
| 3k ≤ m < 4k | Both token types keep returning | 01111011111 repeated forever |

On a sweep started at pair phase p mod 2, U copies on even pair
indices and V on odd indices. For U^a V^b the next sweep starts
at p+a+b with counts ⌊(a+1−(p mod 2))/2⌋ and
⌊(b+((p+a) mod 2))/2⌋. The boundary a = 2b+(p mod 2)
drains by halving. The region b+(p mod 2) ≤ a < 2b+(p mod 2)
is invariant, with both new counts positive. See `pass`, `drains`,
`formula`, `first`, `permanent`, `passes` and `classification`.
No finite automaton can separate the cases, even restricting k
to multiples of any prescribed positive integer. See `nonregular`
and `hard`. There is one positive word per length in this promise.

## The cell carrying exhaustion

For any Queue clock and any prescribed finite horizon, one common
time shift calibrates tap 3i+2 to high on empty tape and low on
every nonempty tape at every legal command i in the horizon.
No extra mark is appended to the tape. The singleton launches are
5 and 7 times 2^(3i). Their gap is a quarter period at this tap.
A half-period shift complements either bit. The four quarter
shifts therefore produce all four ordered pairs. Empty has launch
2^(3i), half a period before singleton zero, so the 00 calibration
makes it high. Suffixes and subsequent choices leave the two
readings unchanged. See `Spark.advance`, `Spark.fitted`,
`Spark.Ready.localAt` and `Spark.Local.physical`.

For the promise take a = 2^(3I) − launch(0,U^(4k)V^(2k)). The
raw table has base period 16. A common multiplier M ≡ 1 mod 16
retains all calibrated legal readings. At elapsed strobe a every
negative has a distinct absolute dyadic order 6m+1. The
[Dial](FORWARD_LOOM_DIAL.md) construction uses these k reference
dates to choose M with every such reading low. The date actually
passes a complete parse of the singleton 1 at address 6m+1, never
a legal address divisible by three. It lies strictly inside a real
Queue wait after the initial tape has been consumed. See `sample`,
`chosen`, `unrelated`, `unaligned` and `crossing`.

The finite encoding has a period-143 western tail, data from site
9 and a blank east. Its geometry and rate use length alone. The
only word-dependent input is the initial Queue launch. The
calibrated tap and the whole region above it survive installation
at all ordinary ticks. `original` recovers the input from the row
at age zero. `loaded`, `raw`, `history`, `prior` and `genuine` prove
the literal table, actual unique waits, earlier low cells and
first true empty parse. In particular the terminal cell is the
receiver input itself.

| Quantity | Value |
| --- | --- |
| Ordinary contact T | 16 M a |
| Empty cell at T | H = 159 + 104T |
| First missing high at site 2 | 314 + 209T |
| First spatial 0011 | 315 + 209T |

The fixed active-high Flare opening occupies the 17 sites just
below H. During setup, lower cells may depend on the upper orbit
through the inverse construction. After setup every update is
ordinary Rule 30. See `opening`, `actual`, `pin`, `periodic`,
`rhythm`, `broken`, `date`, `word`, `spatial` and `initialized`.
The alarm equivalence uses no upper time cutoff.

## Causal control and boundary

On the positive run, flip only H at T. The edited row has no empty
parse at any address. Keeping the original history up to T, the
edited continuation restores the exact oscillator forever and
never produces the spatial word. In fact every upper suffix with
the same receiver and low H gives the same rejection. See `one`,
`erased`, `veto`, `suppress` and `Spark.Gate.reject`. This edit
is a separate diagnostic.

The oscillator is stationary. The table parser, legal-launch
times and moving test sites remain external descriptions. The
installation uses the known positive exhaustion age at this
length, with off-schedule calibration against the other promised
words. It opens once. It does not find an arbitrary unknown
emptying date, and no universality claim follows.
