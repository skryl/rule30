import Rule30.PentaTernDelay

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

def Shared (p : Program Q) (S : List (Label Q)) (x : Row) (f : Points Q) (j : Nat) :=
  ∃s, Ready (f j).1 s ∧ holds x (ticks p S*j) s

def Match (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (x : Row) (f : Points Q) (j : Nat) :=
  Shared p S x f j ∧ feed p S s x j=(f j).2

theorem nextPhase (m : Mount p S s₀ x) (g : Wired p S s₀ f) {j : Nat}
    (e : Match p S s₀ x f j) :
    Shared p S x f (j+1) := by
  obtain ⟨⟨s,a,b⟩,c⟩ := e
  have d := scheduled m j
  rw [c] at d
  have t := localEnd m.localRule b d
  rw [cadence] at t
  refine ⟨eval (script p S (f j).2) s,?_,?_⟩
  · rw [g.advance]
    dsimp only [out,circuit,Drum.runBits]
    exact Cord.runPlain a (script p S (f j).2)
  rw [Nat.mul_succ]
  exact t

theorem sameLamp (m : Mount p S s₀ x) {j : Nat} (e : Match p S s₀ x f j)
    (k : Nat) (l : k<ticks p S) :
    lamp x (ticks p S*j+k)=(record (f j).1 (script p S (f j).2) k).1 := by
  obtain ⟨⟨s,a,b⟩,c⟩ := e
  have d := scheduled m j
  rw [c] at d
  rw [Cord.agree a]
  exact localStep m.localRule b d k (by rwa [cadence])


theorem relay (h : Covers S) (m : Mount p S s₀ x) {j : Nat}
    (e : Match p S s₀ x (play p S s₀) j) (i : Nat) (l : i<3) :
    feed p S s₀ x ((start s₀).length+3*j+i)=
    (play p S s₀ ((start s₀).length+3*j+i)).2 := by
  funext a
  rw [delayed _ _ _ _ j i l a,carry _ _ _ j i l]
  dsimp only [out,circuit]
  rw [lookup _ _ _ i l a]
  exact sameLamp m e _ (portBound h _ i l a)


end Rule30.Penta.Tern
