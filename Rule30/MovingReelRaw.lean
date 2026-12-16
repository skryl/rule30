import Rule30.MovingReelSweep

/-! The three operands are consecutive physical cells. Any subset
can be changed without modifying the prefix or the exterior. -/
namespace Rule30.MovingReel
open Packet Plan.Packed

def raw (a b c : Bool) := join 1 4 13 (digits (!a) (!b) c).val

def assign (x : Row) (p : Int) (u v w : Bool) : Row := fun j =>
  if j=p then w else if j=p+1 then !v else if j=p+2 then !u else x j

def Triple (x : Row) (p : Int) (a b c : Bool) := Has x (p-4) 7 (raw a b c)

variable {x : Row} {p : Int} {a b c : Bool}

theorem Triple.cells (h : Triple x p a b c) :
    x p=c ∧ x (p+1)=(!b) ∧ x (p+2)=(!a) := by
  have r := (Has.split (m:=3) h).2
  rw [show p-4+↑(4:Nat)=p by omega] at r
  have u := r 0 (by decide)
  have v := r 1 (by decide)
  have w := r 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  cases a <;> cases b <;> cases c <;> exact ⟨u.symm,v.symm,w.symm⟩

theorem Triple.assigned (h : Triple x p a b c) (u v w : Bool) :
    Triple (assign x p u v w) p u v w := by
  have r := (Has.split (m:=3) h).1
  apply Has.append (n:=4) (m:=3)
  · intro i hi
    rw [r i hi,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  intro i hi
  rw [show p-4+↑(4:Nat)=p by omega, assign]
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with l|l|l <;> subst i <;>
    simp [digits,Nat.testBit,show p+1≠p by omega,show p+2≠p by omega] <;> cases u <;> cases v <;> cases w <;> decide

theorem Triple.emit (h : Triple x p a b c) : run x 4 p=rule a b c := by
  obtain ⟨s,r⟩ := extra h 2
  have q := r.after (m:=1) 4 (by decide) 0 (by decide)
  rw [show p-4+↑(4:Nat)+↑(0:Nat)=p by omega] at q
  rw [←q]
  exact (show ∀ u v w : Bool, ∀ z : Fin 4,
    (evolve (join 1 7 (raw u v w) z.val) 4).testBit 0=rule u v w by decide +kernel) a b c s

end Rule30.MovingReel
