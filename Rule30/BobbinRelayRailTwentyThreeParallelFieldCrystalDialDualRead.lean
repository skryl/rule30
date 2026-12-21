import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDualMark

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two naked output cells and a reusable Pair label in the same run.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Dual
open Adder Pair
variable {a₁ b₁ c₁ : Bool}

theorem pins (a b : Bool) (s : Tape) (j : Nat) :
    load a b s j=if j=4 then a else if j=5 then b else load false false s j := by
  have q : ∀j : Fin 56, (word a b).testBit j.val=
      if j.val=4 then a else if j.val=5 then b else (word false false).testBit j.val := by
    cases a <;> cases b <;> decide +kernel
  rw [load,load,Crystal.plate,Crystal.plate,Rec.concat,Rec.concat]
  by_cases l : j<56
  · rw [if_pos l,if_pos l]
    exact q ⟨j,l⟩
  rw [if_neg l,if_neg l,if_neg (by omega : j≠4),if_neg (by omega : j≠5)]

theorem observe (hn : 2≤n) (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) :
    steps x 41 (n+55)=sum a₁ b₁ c₁ ∧ steps x 98 (n+145)=carryBit a₁ b₁ c₁ := by
  have e : ∀a b c : Bool, (signal (value a b c))[5]?=
      some (if sum a b c then hot else warm) := by decide +kernel
  have f : ∀a b c : Bool, (label (encode (value a b c)))[2]?=
      some (if carryBit a b c then hot else cold) := by decide +kernel
  obtain ⟨v,_⟩ := Piece.clock (emit a₁ b₁ c₁) hn h.future d
  have m := (step hn h d).1
  have r := extract (n:=n+55) (x:=steps x 36) ⟨v⟩ 5 (e a₁ b₁ c₁)
  have t := extract (n:=n+145) m 2 (f a₁ b₁ c₁)
  rw [←steps_add] at r t
  refine ⟨r.trans ?_,t.trans ?_⟩
  · cases sum a₁ b₁ c₁ <;> rfl
  · cases carryBit a₁ b₁ c₁ <;> rfl

theorem cells (hn : 2≤n) (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) :
    Rule30.run (RingScan.row x) 41 (41-↑(n+55:Nat))=sum a₁ b₁ c₁ ∧
    Rule30.run (RingScan.row x) 98 (98-↑(n+145:Nat))=carryBit a₁ b₁ c₁ := by
  have r := observe hn h d
  rw [←run_eq,←run_eq] at r
  simpa only [RingScan.atTime,Cascade.frame,Int.zero_add] using r

end Dual

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
