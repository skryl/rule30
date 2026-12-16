import Rule30.PentaTernStage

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

theorem detects (h : Covers S) (g : Wired p S s₀ f) :
    (∃j,flag p S f j=true) ↔ ∃k,Triad.output p s₀ k=true := by
  constructor
  · rintro ⟨j,a⟩
    obtain ⟨k,i,rfl,l⟩ := cover s₀ j
    exact ⟨k,(trace h g k).mp ⟨i,l,a⟩⟩
  rintro ⟨k,a⟩
  obtain ⟨i,_,r⟩ := (trace h g k).mpr a
  exact ⟨_,r⟩

theorem repeats (h : Covers S) (g : Wired p S s₀ f) :
    (∀n,∃j,n≤j ∧ flag p S f j=true) ↔ ∃j,flag p S f j=true := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨j,_,r⟩ := a 0
    exact ⟨j,r⟩
  intro a n
  obtain ⟨k,b⟩ := Triad.complete ((Triad.correct _ _).mp ((detects h g).mp a))
  obtain ⟨i,_,r⟩ := (trace h g (k+n)).mpr (b _ (by omega))
  have := grows s₀ (k+n)
  exact ⟨_,by omega,r⟩

open DoubleRelay.Bobbin

def signal (p : Two.CM.Table) (σ : Two.CM.State) :=
  let S := alphabet Universal.size
  flag Universal.program S (play Universal.program S (Triad.instanceFor p σ))


/-- Universal with the explicit positive copy schedule. Unassisted
Rule 30 delivery to these pins remains a separate obligation. -/
theorem universal (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃j,signal p σ j=true) ↔ Two.CM.Terminates p σ :=
  (detects (all Universal.size) (actual Universal.program _ (Triad.instanceFor p σ))).trans
    (Triad.universal p σ)

theorem recurrent (p : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃j,n≤j ∧ signal p σ j=true) ↔ Two.CM.Terminates p σ :=
  (repeats (all Universal.size) (actual Universal.program _ (Triad.instanceFor p σ))).trans
    (universal p σ)


end Rule30.Penta.Tern
