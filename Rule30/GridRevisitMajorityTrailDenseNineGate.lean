import Rule30.GridRevisitMajorityTrailDenseNineOrbit
import Rule30.BobbinRelayRecPhysical

/-!
The sixth stored bit is rewritten from two neighboring operands, then used one turn later as a gate on a separate bit. Replacing only that cell leaves all other inputs and the clock intact.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine
open ForwardLoom.Bobbin.Relay
variable {a b : Word} {v : Bool}

theorem Holds.raw (h : Holds x a) (l : n<9) : x n=bit a n :=
  (h n (by omega)).trans (Nine.pin a l)

theorem Holds.generator (h : Holds x a) :
    frame x 128 6=(!(x 6 ^^ x 7)) ∧ frame x 128 8=(!x 8) ∧
    frame x 128 5=(!(x 5 ^^ (x 8 && !x 6))) := by
  have r:=action a
  have g (y : Row) (v : Word) (u : Holds y v) :
      y 5=bit v 5 ∧ y 6=bit v 6 ∧ y 7=bit v 7 ∧ y 8=bit v 8 :=
    ⟨u.raw (n:=5) (by decide),u.raw (n:=6) (by decide),u.raw (n:=7) (by decide),u.raw (n:=8) (by decide)⟩
  obtain ⟨u5,u6,u7,u8⟩:=g _ _ h
  obtain ⟨v5,v6,_,v8⟩:=g _ _ h.turn
  rw [v5,v6,v8,u5,u6,u7,u8]
  exact ⟨r.2.2.1,r.1,r.2.2.2.1⟩

def overwrite (a : Word) (v : Bool) : Word :=
  ⟨((a.val&&&447) ||| (v.toNat<<<6))%512,Nat.mod_lt _ (by decide)⟩

theorem single : ∀a : Word,∀v : Bool,∀k : Fin 9,
    bit (overwrite a v) k.val=(if k.val=6 then v else bit a k.val) := by
  decide +kernel

def replace (x : Row) (v : Bool) : Row :=
  fun i=>Rec.trial x 128 (6+128) v (i+128)

theorem same (x : Row) (v : Bool) (i : Int) :
    replace x v i=if i=6 then v else frame x 128 i := by
  simp [replace,Rec.trial,frame,show i+128=134 ↔ i=6 by omega]

theorem Holds.overwrite (h : Holds x a) (v : Bool) :
    Holds (replace x v) (Nine.overwrite (map a) v) := by
  intro i l
  rw [same]
  by_cases u : 9≤i
  · rw [if_neg (by omega),h.turn i l,fixed _ _ (.inr u)]
  let j : Fin 9 := ⟨i.toNat,by omega⟩
  rw [show i=(j.val:Int) by exact (Int.toNat_of_nonneg l).symm,pin _ j.isLt]
  change _=bit _ _
  rw [single,h.turn.raw j.isLt]
  split <;> split <;> first | rfl | omega

theorem Holds.consumed (h : Holds x a) (v : Bool) :
    frame (replace x v) 128 5=(!(frame x 128 5 ^^ ((!x 8) && !v))) := by
  rw [(h.overwrite v).generator.2.2,same,same,same]
  simp [h.generator.2.1]

theorem Holds.uses (h : Holds x a) :
    frame x 256 5=(x 5 ^^ (x 8 && !x 6) ^^ (!x 8 && (x 6 ^^ x 7))) := by
  rw [show 256=128+128 by rfl,Ruler.add,h.turn.generator.2.2,
    h.generator.1,h.generator.2.1,h.generator.2.2]
  cases x 5 <;> cases x 6 <;> cases x 7 <;> cases x 8 <;> rfl

theorem Holds.active (h : Holds x a) (e : x 8=false) :
    frame (replace x (!frame x 128 6)) 128 5=(!frame x 256 5) := by
  rw [h.consumed,h.uses,h.generator.1,h.generator.2.2,e]
  cases x 5 <;> cases x 6 <;> cases x 7 <;> rfl

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
