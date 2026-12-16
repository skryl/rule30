import Rule30.MarchMaskCarry

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

/-! First changed mask reaches the actual command site as the
rightmost difference. Equal later masks give complete row agreement
at this instant except for that one command cell. -/
open Log (Tape Diff)
open Toggle (frame)
open Sand (Difference)
variable {k : Nat} {x y : Tape}

theorem clock (f : Gates) (k : Nat) :
    Toggle.elapsed (plan f) k=52+748*k ∧ Toggle.shift (plan f) k=26+343*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Toggle.elapsed,Toggle.shift,ih.1,ih.2]
    simp [plan,Toggle.time,Toggle.distance];omega

def armRow (f : Gates) (z : Row) (k : Nat) :=
  Tap.ask (frame z (plan f) k) (plan f k)

theorem atSite (f : Gates) (a b : Bool) (w : Diff x y k) (l : k<n) :
    Difference (armRow f (seed f x n a b) k) (armRow f (seed f y n a b) k) (-1) := by
  have d := Tap.moved (launch f a b w l) (Toggle.elapsed (plan f) k)
    (-(Toggle.shift (plan f) k:Int))
  have h := Tap.moved d 618 (-278)
  have c := clock f k
  rw [show pos k+↑(Toggle.elapsed (plan f) k)- -(Toggle.shift (plan f) k:Int)+↑(618:Nat)-(-278)=
    -1 by unfold pos;omega] at h
  rw [armRow,armRow,Tap.arrive,Tap.arrive]
  simp only [plan,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at *
  exact h

theorem after (f : Gates) (s : Int) (i n : Nat) (e : ∀j≥i,x j=y j) :
    rail f x s i n=rail f y s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [rail,rail,e i (by omega),ih (i+1) (fun j h=>e j (by omega))]

theorem west (f : Gates) (x : Tape) (a b : Bool) (l : k<n) :
    Echo.West (armRow f (seed f x n a b) k)
      (Toggle.head (rail f x (Toggle.phase (plan f) n) (k+1) (n-(k+1)))
        (Tap.raw (seed f x n a b) (plan f) k)) := by
  have u := recurrence f x n a b (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,rail] at u
  rw [Tap.raw,command f x n a b l,armRow,show plan f k=⟨f k,0⟩ from rfl]
  exact (contact u.1 u.2).2.1

theorem fit (f : Gates) (a b : Bool) (w : ∀i,i≠k → x i=y i) (l : k<n) :
    Switch.set (armRow f (seed f x n a b) k)
      (Tap.raw (seed f y n a b) (plan f) k)=armRow f (seed f y n a b) k := by
  funext j
  rw [Switch.set]
  split
  · subst j;rfl
  by_cases h : j< -1
  · rw [west f x a b l _ (by omega),west f y a b l _ (by omega),
      Toggle.sameHead _ _ _ h,Toggle.sameHead _ (Tap.raw (seed f y n a b) (plan f) k) _ h,
      after (y:=y) f _ _ _ (fun i g=>w i (by omega))]
  by_cases e : x k=y k
  · have r : x=y := by
      funext i
      by_cases v : i=k
      · rwa [v]
      exact w i v
    rw [r]
  exact (atSite f a b (x:=x) (y:=y) ⟨fun i g=>w i (by omega),e⟩ l).2 j (by omega)

end Rule30.MovingReel.March.Mask
