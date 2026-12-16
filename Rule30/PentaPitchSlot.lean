import Rule30.PentaPitchClose

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Control (Dense.load)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}

def Ready (R : Nat) (t q : Bool) (x y : Row) :=
  Live x (front R false) (back R t y) (phase q)

theorem absent (h : Ready R t q x y) : x (-1)=false := Five.Live.command h

theorem admit (h : Ready R t q x y) (b : Bool) :
    Live (Cord.set x b) (front R b) (back R t y) (phase q) := by
  cases b with
  | false =>
    have e : Cord.set x false=x := by
      funext i
      by_cases u : i= -1
      · rw [u,Cord.set,if_pos rfl,absent h]
      exact Cord.replace _ _ _ u
    rwa [e]
  | true =>
    have e : Cord.set x true=Recurrent.toggle x (-1) := by
      funext i
      rw [Cord.set,Recurrent.toggle]
      by_cases u : i= -1
      · rw [u,if_pos rfl,if_pos rfl,absent h];rfl
      rw [if_neg u,if_neg u]
    rw [e]
    exact Five.Live.reverse (b:=false) (w:=zeros (15*R-1)) h


def next (R : Nat) (x : Row) (b : Bool) := Tern.frame (Cord.set x b) (width R)
def tap (x : Row) (b : Bool) (i : Nat) := Tern.lamp (Cord.set x b) i

theorem slot (l : 2≤R) (h : Ready R t q x y) (b : Bool) :
    x (-1)=false ∧ Held (next R x b) y (phase (xor q (b && t))) ∧
    ∀r i,i<15*R → i%5=column r → tap x b i=(b && decide (q=r)) := by
  have a := admit h b
  exact ⟨absent h,finishAt l a,tag a⟩

theorem choice (l : 2≤R) (h : Ready R t q x y) (b r : Bool) :
    tap x b (column r)=(b && decide (q=r)) := by
  have d : column r<5 := by cases r <;> decide
  exact (slot l h b).2.2 r _ (by omega) (Nat.mod_eq_of_lt d)


end Rule30.Penta.Pitch
