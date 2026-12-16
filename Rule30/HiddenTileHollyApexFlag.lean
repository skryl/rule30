import Rule30.TagRelayApexLaunch

/-! The same 400-cell packet contains a raw four-bit state label,
a zero-head tap and a consecutive alarm flag. The flag is present
at the specified four sites exactly for the label fifteen. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

def value (i : Nibble) : Nibble :=
  [12,11,1,13,2,15,6,7,8,0,9,4,5,10,14,3][i.val]!
def phase (v : Nibble) : Nibble :=
  [9,2,4,15,11,12,6,7,8,10,13,1,0,3,14,5][v.val]!

def raw (x : Row) := (x (-611)).toNat + 2*(x (-612)).toNat +
  4*(x (-491)).toNat + 8*(x (-387)).toNat

def flag (x : Row) :=
  !(x (-613)) && x (-612) && x (-611) && !(x (-610))

theorem inverse (v : Nibble) : value (phase v)=v := by decide +revert +kernel
theorem alarm (v : Nibble) : phase v=5 ↔ v=15 := by decide +revert +kernel

private theorem checked (i : Nibble) :
    (pulse i).testBit 4=decide (value i=14) ∧
    (!(pulse i).testBit 32 && (pulse i).testBit 33 && (pulse i).testBit 34 &&
      !(pulse i).testBit 35)=decide (value i=15) ∧
    ((pulse i).testBit 34).toNat+2*((pulse i).testBit 33).toNat+
      4*((pulse i).testBit 154).toNat+8*((pulse i).testBit 258).toNat=(value i).val := by
  decide +revert +kernel

theorem display {v : Nibble} {x y : Row} (g : Ready x (Rule30.TagRelay.Apex.load y) (phase v)) :
    run x 662 (-641)=decide (v=14) ∧
    flag (run x 662)=decide (v=15) ∧ raw (run x 662)=v.val := by
  have a := (Rule30.TagRelay.Apex.launch g).2
  have z := checked (phase v)
  rw [inverse,←a 4 (by decide),←a 32 (by decide),←a 33 (by decide),
    ←a 34 (by decide),←a 35 (by decide),←a 154 (by decide),←a 258 (by decide)] at z
  exact z

end Rule30.TagRelay.Apex.Repeater
