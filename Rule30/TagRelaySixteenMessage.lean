import Rule30.TagRelaySixteenPass

/-! Sixteen synchronized spatial messages from the common phase-93 receiver.
All sixteen remain distinct even on the first eight sites. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble)

def message (i : Nibble) : Nat := [
  243220050071, 55180666817, 4921126346, 67868907178,
  209077968610, 176318404415, 161770844285, 34884646189,
  125500044854, 12141603318, 269787698073, 205656161758,
  248751026009, 166510279862, 230927481367, 62111411215][i.val]!

theorem distinct_byte (i j : Nibble) :
    (message i &&& 255)=(message j &&& 255) ↔ i=j := by decide +revert +kernel

end Rule30.TagRelay.Sixteen
