# One quotient digit feeds the next arithmetic step

`Rule30.DoubleTapePentPrimeAlarm` proves serial multiplication by
three and its inverse on n low binary digits. Division has a live
feedback path. Each newly written quotient digit is stored in a packet
and supplied to the next full adder on the same Rule 30 orbit.

## Register and arithmetic

The register is (a,c), the previous digit of the number being tripled
and its carry. A column takes input bit x, writes w = x XOR a XOR c,
and then updates to (z, majority(a,c,z)). The multiplication reader
uses z = x. The division reader uses z = w.

For initial register (0,0), input X, written word Y and final
register sum S, the exact integer identities are

```
multiplication       3X = Y + 2ⁿ S
division             3Y = X + 2ⁿ S
```

Thus Y in division mode is the 2-adic quotient modulo 2ⁿ.
It is the ordinary quotient precisely on a zero return, equivalent
to 3 dividing X. Multiplication returns zero precisely when 3X fits.
`Prime.restore` proves the two low-word operations are inverses at
any common width, with matching final registers. In division mode
`Prime.Live.division` uses only digit and register measurements.

The arithmetic register is carried in packet labels (2,4,3,0) indexed
by a+2c. At a packet boundary the raw OR of sites +2 and +7 is a.
XOR with site +5 recovers c. The next input is the complement of the
single pending bit. It is separated from the packet by an arbitrary
blank gap g = 4 + 4k. At tick 14+g, site −7−g, the first command's
high digit is overwritten with w. Both directions use six commands.

| Direction | First word before write | Other five words |
|---|---:|---|
| Multiply | 109573 | 117591, 280020, 140453, 140453, 140453 |
| Divide | 55140 | 322553, 140453, 140453, 140453, 140453 |

The first packet starts 533 ticks after release and 246 sites west
of the station flag. Each column advances 92+g ticks and 42+g sites
west. One stationary return takes T = 5836 + n (556 + 44k) ticks.

## Why the write matters

`Prime.Live.feedback` traces the written bit into the next addition.
A single edit of the high command digit has exactly the downstream
effect of complementing its source bit. The unread suffix and physical
timing are unchanged. For division the two register sums remain
different at every subsequent boundary (`Live.no_merge`), and every
two consecutive later quotient positions include at least one changed
write (`Live.every_pair`). An isolated later quotient digit may agree.

The terminal uses the fixed detector on sites −60 through 3, with
period-101 west and blank east exteriors. Its unique possible first
hit date is T + 78 + 820 (20 + floor(T/4)). `Prime.division_alarm`
and `Prime.multiplication_alarm` give the exact first-hit tests.
`Prime.suppress` proves that for a divisible input changing **any**
one quotient write suppresses the alarm forever.

```sh
lake build Rule30.DoubleTapePentPrimeAlarm
python3 -m unittest discover -s tests -p 'test_double_tape_pent_prime.py' -v
python3 -m research double_tape_pent_prime 3 --scan
python3 -m research double_tape_pent_prime 3 --edit 0 --scan
```

Both two-bit scans run through tick 1,447,766. The ordinary board
first fires there and the edited one stays quiet. All command words
and spacings are fixed independently of the quotient and trigger.

This construction carries one delayed digit and one carry across
columns. It consumes a supplied word in one sweep. It does not retain
the entire computed number as an independently addressable counter.
