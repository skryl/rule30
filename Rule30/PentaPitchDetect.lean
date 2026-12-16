import Rule30.PentaPitchStage

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

theorem detects (g : Wired p c d s₀ w f) :
    (∃j,flag p c d f j=true) ↔ ∃k,Triad.output p s₀ k=true := by
  constructor
  · rintro ⟨j,a⟩
    obtain ⟨k,i,rfl,l⟩ := cover c s₀ j
    exact ⟨k,(trace g k).mp ⟨i,l,a⟩⟩
  rintro ⟨k,a⟩
  obtain ⟨i,_,r⟩ := (trace g k).mpr a
  exact ⟨_,r⟩

theorem repeats (g : Wired p c d s₀ w f) :
    (∀n,∃j,n≤j ∧ flag p c d f j=true) ↔ ∃j,flag p c d f j=true := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨j,_,r⟩ := a 0
    exact ⟨j,r⟩
  intro a n
  obtain ⟨k,b⟩ := Triad.complete ((Triad.correct _ _).mp ((detects g).mp a))
  obtain ⟨i,_,r⟩ := (trace g (k+n)).mpr (b _ (by omega))
  have := grows c s₀ (k+n)
  exact ⟨_,by omega,r⟩

open DoubleRelay.Bobbin

end Rule30.Penta.Pitch
