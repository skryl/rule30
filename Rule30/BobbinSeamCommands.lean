import Rule30.BobbinSeamTest

/-! Each claimed Boolean signal is an executed command on the same Rule 30 run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def command (j : Nat) := Weft.lead 2+j

theorem executed (a b d : Bool) {r : Digit} {z : Word}
    (l : j≤tick) (p : phase j=r) (e : (line source (input a b) j).head?=some d)
    (f : birth r=z) : Hinge.Command test [a,b] (command j) r d z := by
  apply Hinge.command
  · exact starts a b (j+1) (by omega)
  · rw [command,aligned,p]
  · rw [command,installedInput,e]
  exact f

theorem literalCommands (a b : Bool) :
    Hinge.Command test [a,b] (command 75) 0 a P ∧
    Hinge.Command test [a,b] (command 80) 0 b P :=
  ⟨executed _ _ _ (by decide) rfl (first a b).1 rfl,
   executed _ _ _ (by decide) rfl (first a b).2 rfl⟩

theorem gates (a b : Bool) :
    Hinge.Command test [a,b] (command 235) 0 (a || b) P ∧
    Hinge.Command test [a,b] (command 240) 0 (a && b) P ∧
    Hinge.Command test [a,b] (command tick) 3 (a ^^ b) [false] := by
  exact ⟨executed _ _ _ (by decide) rfl (by rw [(fresh a b).1];rfl) rfl,
    executed _ _ _ (by decide) rfl (fresh a b).2 rfl,
    executed _ _ _ (Nat.le_refl _) rfl (by rw [observed];rfl) rfl⟩

theorem bankSeen (a b : Bool) :
    240<bankAt a b ∧ bankAt a b<tick ∧
    ∃ z,Hinge.seen test [a,b] (command (bankAt a b)) z ∧
      scan (phase (command (bankAt a b))) z=verdict (a.toNat+b.toNat) := by
  have e : 240<bankAt a b ∧ bankAt a b<tick := by cases a <;> cases b <;> decide
  refine ⟨e.1,e.2,_,printed a b _ (by exact Nat.le_trans (Nat.le_of_lt e.2) (Nat.le_succ _)),?_⟩
  rw [command,aligned]
  exact handoffAt a b

theorem alternate (a b c : Bool) :
    Hinge.seen test [a,b] (command 235) ((a || b)::saved a b) ∧
    (∃ y,line source y (command 235)=c::saved a b) ∧
    (∀ y,line source y (command 235)=c::saved a b →
      ((∃ j,line source y j=[]) ↔ (c ^^ (a && b))=true)) := by
  have z := printed a b 235 (by decide)
  rw [(fresh a b).1] at z
  exact ⟨z,⟨_,(Spool.restart _ _ 0).1⟩,fun _ e =>
    redirected a b c (by rw [command,aligned];rfl) e⟩

theorem finalChoice (a b c : Bool) :
    let rest := suffix (a.toNat+b.toNat)
    Hinge.seen test [a,b] (command tick) ((a ^^ b)::rest) ∧
    (∃ y,line source y (command tick)=c::rest) ∧
    ∀ y,line source y (command tick)=c::rest →
      ((∃j,line source y j=[]) ↔ c=true) ∧ (c=false → Pops.Growing y) ∧
      (c=true → line source y (command tick+lag (a.toNat+b.toNat))=[]) := by
  have z := printed a b tick (Nat.le_succ _)
  rw [observed] at z
  exact ⟨z,⟨_,(Spool.restart _ _ 0).1⟩,fun _ e => choice c e (by rw [command,aligned];rfl)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
