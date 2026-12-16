import Rule30.PentaPitchArm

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
variable {X : Wire.Film}

theorem driving (g : Wired p c d s₀ w f) (l : 10≤c.size) (t : Nat) (i : Int) :
    arm c (line p c d s₀ (film c f) t) i=true ↔
      ∃j,t=duration c*j ∧ i+drift c j= -1 ∧ (f j).2=true := by
  rw [armAt]
  constructor
  · rintro ⟨m,rfl,rfl,b⟩
    by_cases u : width c.size∣m
    · obtain ⟨j,rfl⟩ := u
      rw [taken g l] at b
      exact ⟨j,by rw [duration,Nat.mul_assoc],by unfold Wire.pin drift;omega,b⟩
    rw [other p c d s₀ _ m u] at b
    contradiction
  rintro ⟨j,rfl,r,b⟩
  exact ⟨width c.size*j,by rw [duration,Nat.mul_assoc],by unfold Wire.pin;unfold drift at r;omega,
    (taken g l j).trans b⟩

theorem quiet (g : Wired p c d s₀ w f) (l : 10≤c.size) (x : Row) {t : Nat}
    (a : ¬duration c∣t) : drive c x (line p c d s₀ (film c f) t)=x := by
  funext i
  have b : arm c (line p c d s₀ (film c f) t) i=false := by
    cases h : arm c (line p c d s₀ (film c f) t) i
    · rfl
    obtain ⟨j,v,_⟩ := (driving g l t i).mp h
    exact (a ⟨j,v⟩).elim
  rw [drive,b,Bool.or_false]


def before (c : Code Q) (f : Points) (j : Nat) : Row := fun i => (f j).1 (i+drift c j)

theorem accepts (g : Wired p c d s₀ w f) (l : 10≤c.size) (j : Nat) :
    drive c (before c f j) (line p c d s₀ (film c f) (duration c*j))=
    film c f (duration c*j) := by
  obtain ⟨q,h⟩ := armed g j
  funext i
  have e := within c f j 0 (spanPos c) i
  rw [Nat.add_zero,run,startRow,Cord.set] at e
  rw [drive,before,e]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,driving g l]
  have m (k : Nat) : duration c*j=duration c*k ↔ k=j :=
    ⟨fun a => (Nat.eq_of_mul_eq_mul_left (spanPos c) a).symm,fun a => by rw [a]⟩
  simp only [m,exists_eq_left]
  split
  · rename_i a
    rw [a,absent (prepare h)]
    simp
  rename_i a
  simp [a]


end Rule30.Penta.Pitch
