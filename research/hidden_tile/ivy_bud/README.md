# A hidden cell survives the Ivy reset

Apply the ordinary Ivy command that sends **every** input to
packet 00. Eight sites agree that the packet has been cleared.
Ten sites from its start a separate bit remembers the AND of the
actual generated child and the retained input. A different reader
can recover that bit after any number of holds. It controls the
next raw Queue writer at the original physical site.

Import `Rule30.HiddenTileIvyBudIsolate`. The namespace is
`Rule30.HiddenTile.Ivy.Bud`. [Installation](../../../Rule30/HiddenTileIvyBudInstall.lean)
gives a finite patch between periodic exteriors for each storage
length n. Only sites 16856 and 16857 depend on the input pair.

## Coordinates

Put M = n+2 and P = 194945+219M. For turn k add kP to every tick.
Let i = (a,b) denote its initial logical pair.

| Tick | Absolute sites | Event |
| ---: | --- | --- |
| 0 | 16856,16857 initially, then 16860,16863 | Initial pair |
| 15977 | 1611 through 1842 | Whole raw input for a |
| 15977 | 1640 | Writer |
| 16075 | 1733 | Generated child on one, idle on zero |
| 194945+180M | 16856+18M through 16863+18M | Reset packet 00 |
| 194945+180M+39v | 16866+18(M−v) | Stored bit a AND b for 1 ≤ v ≤ n+1 |
| P | 16860,16863 | Two copies of a AND b |

The first launch again uses the singleton reader under (1, ε).
Its zero case performs the empty move. Each new turn restores
the entire western control tape. [Ready.feedback](../../../Rule30/HiddenTileIvyBudSites.lean)
identifies the stored bit with the actual child sample AND b,
then with the next writer and its entire raw input. For 11 this
keeps issuing occupied launches forever. Initial 10 gives one
occupied launch followed by misses.

## What survived the reset

Count positions from the start of a packet. [Reset](../../../Rule30/HiddenTileIvyBudReset.lean)
checks the last twelve commands of the extended eastward leg
without discarding any available high cells. All four cases have
low byte 78. The low fourteen bits are 15438 on 11 and 590
otherwise. Bit 10 already holds the conjunction.

Each group of three commands takes 39 ticks and moves 18 sites
west. These groups compensate the extra travel of the eastward leg.

* The group 10404, 140453, 140453 converts the fourteen-bit
  residue into 2126 or 3150 on twelve sites. A repetition preserves
  the same twelve-bit word. The words differ only at bit 10.
* The group 2721, 140453, 140453 reads those words as ordinary
  packets 00 or 11. [Store](../../../Rule30/HiddenTileIvyBudStore.lean)
  verifies both groups against arbitrary higher material.

At any completed hold the two possible histories agree on the
whole western half-line through the word except for bit 10.
In [Ready.decision](../../../Rule30/HiddenTileIvyBudIsolate.lean) preserve
that common part, set bit 10 either way and replace all higher cells
arbitrarily. The chosen bit decides **every subsequent raw input**.
In [Veto](../../../Rule30/HiddenTileIvyBudVeto.lean), a single flip at any
such hold reverses all later launch values. Flipping a positive
writer or its generated child suppresses the stored one and all
later occupied launches. These are separate diagnostic runs.

The bit survives outside the ordinary eight-cell interface.
The full mutable state of this example still fits in two logical
bits. The number of holds is wired into the recurrent program.
The western exterior can depend on that number.
