import Rule30.HiddenTileHollySixteenTack

/-! Sixteen synchronized spatial messages from the common phase-93 receiver.
All sixteen remain distinct even on the first eight sites. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble)

def message (i : Nibble) : Nat := [
  16008408160, 96062050871, 97698805507, 119202814176,
  206905737662, 108713688955, 106371359806, 246228461040,
  7701531843, 73249958115, 268378935640, 212059573710,
  115210604659, 110310769823, 216011857432, 248656347136][i.val]!

theorem distinct_byte (i j : Nibble) :
    (message i &&& 255)=(message j &&& 255) ↔ i=j := by decide +revert +kernel

end Rule30.TagRelay.Apex
