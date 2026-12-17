# Unbounded Reel words with a fixed Rule 30 receiver

A finite seed supplies any number of independent input pairs for the [Reel cyclic tag system](../../compass_queue/flare_reel/README.md). The first pass physically writes each output and puts it into a new command. At a fixed site, the first two consecutive lows decide emptiness. The alarm needs no rank, queue length or appointment. The entire word also returns on moving probes, repeatedly and in order. Those probes use a clock depending on the width.

For input vector `00101` the first ten heads read `1010011001`. Rule 30 generates `0000010001`, then the productive pairs read `0101`. Both ones survive. Overwriting just the two generated ones, each after its parent pair was consumed, makes the first site-2 alarm arrive at tick 26692. The unedited row has no site-2 alarm at any tick.

## Source and first pass

The ordinary cyclic appendants are `00` and `01`. The vector v has length n and represents one input pair `(!b,b)` per bit. A 1 appends the current word. A 0 appends nothing. The phase advances every time.

* After 2n commands, the tape is the concatenation of `0b` for each b in v.
* After 4n commands, there is one `01` for each high in v. These pairs regenerate indefinitely. An all-low vector reaches the empty tape.

[Bank.autonomous](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankSource.lean) identifies these exact tapes with the observed words at both boundaries and on every complete productive sweep. The first generated tape can hold any of 2ⁿ distinguishable words. The population and the least period of a request stream have no common upper bound over this family. Each individual run uses finitely many slots.

## Coordinates

The seed has its finite patch starting at site 0, Flare period 143 to the west and zeros to the east. It loads one [Penta Splice](../../penta/splice/README.md) OR instruction per operand, then a NOR with zero. The register starts at zero. The final 15-tick [plate](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankDock.lean) uses the same zero reference for either register value. It delivers the actual register to [Flare Pin](../../flare/pin/README.md). No tape successor or OR prefix is evaluated by the installer.

Let T = 65(n+1)+15, A = 32T+180+((54−71T−180) mod 143), E = A+4+27(n+1), D = T+2A−3. The patch width E+8 is at most 2107n+2921 and D ≤ 4225n+5841. For slot i starting at zero put t = 65i, j = E−27i. Let d be the incoming register. Every entry in the table is a literal cell on the same trajectory.

| Tick | Site or interval | Contents |
| --- | --- | --- |
| t+1, t+2 | j−1 | The two original heads !b, b |
| t+3 | j−2 through j+2 | !b, b, 0, 0, b |
| t+3, t+4 | j+1 then j+2 | Generated pair 0, b on one eastward ray |
| t+6 | j−1, j | 0, b again |
| t+13 | j−4 | High bit of the new opcode, b OR d |
| t+65 | j−20 | The new register, b OR d |
| T | A−9 through A | `011011110` followed by the NOR of v |

[Bank.live](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankRead.lean) certifies all slots. [Bank.physical and clocks](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankPulse.lean) prove that site 2 has its first consecutive lows ending at D exactly on halting inputs, with the prescribed heartbeat forever otherwise. [Bank.awake](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankCode.lean) gives a separate simultaneous four-cell test at sites −5, −4, −2, 2. Its positive readings recur beyond every cutoff exactly on halting inputs.

The loading operation uses a reverse scan through the western commands. Later operands need not be single-site substitutions in the seed. The first operand always occupies precisely E−1 independently of the others. Thus [Bank.separate](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankParity.lean) rules out every fixed parity of initial cells in either polarity as the verdict at every width n ≥ 2. Flipping the first operand always changes that parity by a fixed amount but changes the verdict only when all other operands are low.

## Reads after arbitrarily many returns

[Bank.service](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankSlots.lean) proves that the moving site x = tick + E−92i−2 receives 0 then b on consecutive ticks starting at 65i+3+r·Gᵢ for every r ≥ 0. Here Gᵢ = 2^(k+bitLength(k)), k = 46i+5. G₀ is only 256 ticks. This schedule is independent of all slot values and, after positioning the first register, independent of the width.

To synchronize a whole sweep, take P = 2^(bitLength(D)+⌊(E+9+D)/2⌋). The [blank-tail return](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankEcho.lean) covers every probe in the table and the complete site-2 window through D after translating time and site by rP. In later windows this last column is at **2+rP**. Only the first sweep uses site 2 for its stationary decision. P is a sufficient period, potentially very large.

* Window 0 supplies the original pair reads and first written word.
* Window 1 samples the generated pairs at t+3 and t+4, then accepts the t+6 pair only when t+4 was high.
* Subsequent windows use the same raw high to retain the productive pairs. The skip is part of the moving reader. The OR register and the stationary test run without this reader.

The ordered second bits at ticks P⌊k/n⌋+65(k mod n)+4 cycle through v. [Bank.least](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankSlots.lean) proves that one high followed by n−1 lows realizes least period n measured in requests. These are repeated **generated data reads**. The productive cyclic tag tape itself eventually consists solely of identical pairs, or is empty.

## Changing a generated word

At t+3 an operand occurs three times with polarities !b, b, b at j−2, j−1, j+2. Toggle exactly those sites to replace the child after both originals were read. [Bank.reset](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankRank.lean) and [Bank.replace](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankFilm.lean) give equality of the **whole row** to the alternate trajectory at the replacement tick. The register, later commands and final mouth use the new data. No further changes are needed.

For any equal-width sequence z₀, z₁, …, start with only z₀. Change the generated triples on the differing slots in window r to request zᵣ₊₁. [Book.continue, change, away and rest](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankLoop.lean) give exact seams and ordinary Rule 30 between the edits. [Book.reread, stays and clock](../../../Rule30/DoubleRelayBobbinTrackPostFlashBankReport.lean) show that each written bit is next read back *before* the new edit. With no further change it also enters the next OR. Each translated decision window reports the revised word. These changes are causal experiments. The autonomous case uses no edits and initializes no list of future requests.

This is a restricted queue family. The OR is computed during generation. Later sweeps use scheduled reads on recurrences of a finite moving frame. The construction does not handle growth beyond the installed number of slots or a general cyclic tag system.

## Reproduce

```sh
python3 -m research double_relay_bobbin_track_post_flash_bank 00101
python3 -m research double_relay_bobbin_track_post_flash_bank 00101 --rewrite 00000
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_bank.py
```

The replay evolves exact cones for the first window and checks every tick on the stationary column until D. It also runs the first ten rays directly for four visits 256 ticks apart in the unedited nonempty case. Full moving windows at the much larger P come from the Lean proof. The tests compare complete finite difference cones after each diagnostic change.
