import Rule30.HiddenTileRegisterAfter

/-! The input order is B,C,D followed by the population word.
The inverse carries only B,C,D and length and threshold information.
The outer periods have lengths 2 and 26. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits Past base install installed)
open Curtain (top size)

theorem west (k : Nat) (w : Bits) (b c d : Bool) :
    Past (board k w b c d) (base (write k w.length+45)) := by
  have g := (tail b c d).underneath (j:=0) (by decide) drive (write k w.length)
  intro i hi
  rw [board,if_pos (by unfold base at hi;unfold lip;omega)]
  exact g i (by unfold base at hi;omega)

def code (k : Nat) :=
  install (fun a => write k a.tail.tail.tail.length+45)
    (fun a => top (size a.tail.tail.tail.length)+23)
    (fun a => board k a.tail.tail.tail (a.head?.getD false)
      (a.tail.head?.getD false) (a.tail.tail.head?.getD false))

def row (k : Nat) (w : Bits) (b c d : Bool) := (code k).row (b::c::d::w)

theorem prepared (k : Nat) (w : Bits) (b c d : Bool) : Prepared (row k w b c d) k w b c d :=
  installed (size:=fun a => write k a.tail.tail.tail.length+45)
    (endAt:=fun a => top (size a.tail.tail.tail.length)+23)
    (row:=fun a => board k a.tail.tail.tail (a.head?.getD false)
      (a.tail.head?.getD false) (a.tail.tail.head?.getD false))
    (w:=b::c::d::w) (west k w b c d)

theorem correct (k : Nat) (w : Bits) (b c d : Bool) (h : k≤w.count true+1) (t : Nat) :
    detector.fires (run ((code k).row (b::c::d::w)) t) ↔
      t=write k w.length+1 ∧ answer k w b c d=true :=
  (prepared k w b c d).correct h t

theorem eventually (k : Nat) (w : Bits) (b c d : Bool) (h : k≤w.count true+1) :
    detector.eventually ((code k).row (b::c::d::w)) ↔ answer k w b c d=true := by
  constructor
  · rintro ⟨t,p⟩
    exact ((correct _ _ _ _ _ h _).mp p).2
  intro e
  exact ⟨_,(correct _ _ _ _ _ h _).mpr ⟨rfl,e⟩⟩

theorem one (w : Bits) (b c d : Bool) (t : Nat) :
    detector.fires (run ((code 1).row (b::c::d::w)) t) ↔
      t=write 1 w.length+1 ∧ answer 1 w b c d=true :=
  correct 1 w b c d (by omega) t

end Rule30.HiddenTile.Register
