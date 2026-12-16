import Rule30.ForwardLoomCycleEdit

/-! Read-modify-write on successive commands. The register changes
on each ordinary issue, stays intact on a vacancy, and is available
for the next read even with an arbitrarily long unread suffix. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

variable {u : Word} {q c : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem update (g : hit q c=false) (w : Word) :
    let Y := input (u++c::w)
    let X := run Y (Cycle.position u)
    let Z := run X 54
    let D := run X 22
    output D=issued (after (start (u++c::w)) (whereAt (u++c::w) u.length)) ∧
    (output D=Seam.loop ↔ c=true) ∧ (output D=[] ↔ c=false) ∧
    Z 2=(X 2 ^^ (!D 0)) ∧ Z 2=odd (n+c.toNat) ∧
    Tour Z (odd (n+c.toNat)) ∧
    Offer (run Z 22) (turn q c) (arg w) := by
  have a := track h (c::w)
  have b := track (h.snoc g) w
  have f := (emission h (c::w)).2.2.2
  dsimp only
  rw [List.append_assoc,List.singleton_append,Cycle.position,List.length_append,
    List.length_singleton,Nat.mul_succ,run_add] at b
  rw [Cycle.date,run_add] at f
  refine ⟨f,?_,?_,?_,?_,b.1,b.2.2⟩
  · rw [a.2.2.2.1,show arg (c::w)=c from rfl]
    cases q <;> cases c <;> first | contradiction | decide
  · rw [a.2.2.2.1,show arg (c::w)=c from rfl]
    cases q <;> cases c <;> decide
  · have k := a.1.1
    have j := b.1.1
    simp only [east,List.cons.injEq,and_true] at k j
    rw [a.2.2.1,k.2.1,Cycle.position,j.2.1]
    cases c
    · simp [arg]
    simp [arg,stepOdd]
  have j := b.1.1
  simp only [east,List.cons.injEq,and_true] at j
  exact j.2.1

end Rule30.ForwardLoom.Cycle
