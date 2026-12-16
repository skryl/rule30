import Rule30.PentaTernGuard

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

open Control Routing.Op

theorem protectedStep {m : Nat} {z : Row} (g : Screen x m)
    (e : LeftEq (Recurrent.frame x m) z) :
    LeftEq (Recurrent.frame x (m+1)) (Recurrent.frame z 1) := by
  obtain ⟨q,h,c⟩ := g
  intro i l
  have r := shield h c e i l
  rw [Recurrent.frame_add]
  change run (Recurrent.frame x m) 13 (i+13-19)=run z 13 (i+13-19) at r
  change run (Recurrent.frame x m) 13 (i-6)=run z 13 (i-6)
  rwa [show i-6=i+13-19 by omega]

/-- z may differ on the entire half-line starting at the output tap.
It is placed at the same absolute sites at tick 39k+8. -/
def Revision (x : Row) (k : Nat) (z : Row) :=
  ∀i,i< -1-18*(k:Int) → z i=run x (39*k+8) i

def later (z : Row) (k r : Nat) : Row :=
  fun i => run z (5+13*r) (i-6*↑(3*k+1+r:Nat))


theorem laterStep (z : Row) (k r : Nat) :
    later z k (r+1)=Recurrent.frame (later z k r) 1 := by
  funext i
  unfold Recurrent.frame later
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem unaffected {z : Row} {k : Nat} (e : Revision x k z) :
    LeftEq (Recurrent.frame x (3*k+1)) (later z k 0) := by
  intro i l
  unfold Recurrent.frame later
  rw [show 13*(3*k+1)=39*k+8+5 by omega,run_add,Nat.add_zero]
  apply light_cone
  intro j _ a
  exact (e _ (by omega)).symm

theorem behind {z : Row} {k : Nat} (r : Nat) (e : Revision x k z)
    (g : ∀m,3*k+1≤m → m<3*k+1+r → Screen x m) :
    LeftEq (Recurrent.frame x (3*k+1+r)) (later z k r) := by
  induction r with
  | zero => exact unaffected e
  | succ r ih =>
    rw [laterStep,Nat.add_succ]
    exact protectedStep (g _ (by omega) (by omega)) (ih (fun m a b => g m a (by omega)))


end Rule30.Penta.Tern
