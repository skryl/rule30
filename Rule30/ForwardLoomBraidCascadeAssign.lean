import Rule30.ForwardLoomBraidCascadePeriod

/-! A diagnostic assignment writes a single intermediate site at
tick 9. It cannot change the western controls for any later round.
Tests below follow perturbed station words and their outputs. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq)
open Packet (Has evolve agree)

def force (x : Row) (v : Bool) := view (run (edit (run x 9) 1 v) 4) (-10)
def rewrite (z : Nat) (v : Bool) :=
  z ^^^ (if z.testBit 15=v then 0 else 2^15)

def test (s : Bool) (w : Nat) (v raw value : Bool) (target z : Nat) :=
  let i := evolve (cone s w z) 9
  let o := evolve (rewrite i v) 4
  (i.testBit 15 == raw) && (o.testBit 15 == value) && agree 15 o target

variable {x y : Row} {s raw value : Bool} {w target : Nat}

theorem inject {z : Nat} (h : Has x (-14) 24 z) (v : Bool) :
    Has (edit x 1 v) (-14) 24 (rewrite z v) := by
  intro i l
  rw [rewrite,Nat.testBit_xor,edit]
  by_cases a : i=15
  · subst i
    split <;> rename_i e <;> cases g : z.testBit 15 <;> cases v <;> simp_all [Nat.testBit_two_pow] <;> decide
  rw [if_neg (show (1:Int)≠ -14+↑i by omega),←h i l]
  split
  · simp
  rw [Nat.testBit_two_pow]
  simp [Ne.symm a]

theorem protectedWest (l : LeftEq x (instruction s y)) (v : Bool) :
    LeftEq (force x v) y := by
  intro i u
  rw [←(prepared l).2 _ u,force,next,view,view,show 13=9+4 by decide,run_add]
  apply light_cone
  intro j _ a
  rw [edit,if_neg (by omega)]

theorem assign (l : LeftEq x (instruction s y)) (h : Has x 0 15 w)
    (v : Bool) (check : ∀z : Fin 16,test s w v raw value target z.val=true) :
    run x 9 1=raw ∧ force x v 15=value ∧ LeftEq (force x v) y ∧ Has (force x v) 0 15 target := by
  obtain ⟨z,r⟩ := localCone l h
  have a := check z
  simp only [test,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨f,g⟩,t⟩ := a
  have b := r.after 9 (m:=24) (by decide)
  have d := (inject b v).after 4 (m:=16) (by decide)
  refine ⟨(b 15 (by decide)).symm.trans f,(d 15 (by decide)).symm.trans g,protectedWest l v,?_⟩
  intro i u
  rw [d.replace (m:=15) (by decide) t i u,force,view]
  congr 1
  omega

end Rule30.ForwardLoom.Braid.Cascade
