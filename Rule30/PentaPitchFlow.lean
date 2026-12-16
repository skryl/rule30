import Rule30.PentaPitchDrive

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

theorem ticking (c : Code Q) (f : Points) (j n : Nat) (l : n<duration c) (i : Int) :
    step (film c f (duration c*j+n)) i=run (startRow f j) (n+1) (i+drift c j) := by
  simp only [step,within c f j n l,run]
  congr 2 <;> omega

theorem seam (g : Wired p c d s₀ w f) (j n : Nat) (l : n+1=duration c) :
    step (film c f (duration c*j+n))=before c f (j+1) := by
  funext i
  rw [ticking c f j n (by omega),l,before,g.advance,next,Tern.frame,startRow,duration]
  congr 1
  unfold drift
  rw [Nat.mul_succ]
  omega


theorem flowing (g : Wired p c d s₀ w f) (l : 10≤c.size) (t : Nat) :
    drive c (step (film c f t)) (line p c d s₀ (film c f) (t+1))=film c f (t+1) := by
  obtain ⟨j,n,rfl,a⟩ : ∃j n,t=duration c*j+n ∧ n<duration c :=
    ⟨_,_,(Nat.div_add_mod t (duration c)).symm,Nat.mod_lt t (spanPos c)⟩
  by_cases b : n+1=duration c
  · rw [seam g j n b,Nat.add_assoc,b,←Nat.mul_succ,accepts g l]
  have z : ¬duration c∣duration c*j+n+1 := by
    intro d
    have v := Nat.mod_eq_zero_of_dvd d
    rw [Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt (show n+1<duration c by omega)] at v
    omega
  rw [quiet g l _ z,Nat.add_assoc]
  funext i
  rw [ticking c f j n a,within c f j (n+1) (by omega)]


end Rule30.Penta.Pitch
