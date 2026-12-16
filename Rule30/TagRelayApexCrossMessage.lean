import Rule30.HiddenTileHollySixteenTack

/-! Sixteen synchronized spatial messages from the common phase-93 receiver.
All sixteen remain distinct even on the first eight sites. -/
namespace Rule30.TagRelay.Apex.Cross
open HiddenTile.Holly.Home.Sixteen (Nibble)

def message (i : Nibble) : Nat := [
  60116571170, 51788899810, 19774627575, 226854287983,
  214273520689, 132542120855, 271970748551, 267375569389,
  1764956313, 129809980077, 29010793950, 44102967554,
  128934352383, 181910222759, 7712314398, 56936502114][i.val]!

theorem distinct_byte (i j : Nibble) :
    (message i &&& 255)=(message j &&& 255) ↔ i=j := by decide +revert +kernel

end Rule30.TagRelay.Apex.Cross
