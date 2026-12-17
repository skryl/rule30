import Rule30.TrackPairReadNineClock

/-! Nine states are necessary for this signal language on arbitrary
bit streams. This lower bound does not assume a Rule 30 input
and does not exclude simpler detectors on restricted streams. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Shift (Machine)
set_option Elab.async false
set_option maxHeartbeats 1800000

def shortest (t : Nat) := decide (t=2 ∨ t=6)

theorem firstHit : Reader.hit shortest 8=true := by decide +kernel

theorem notBefore (f : Nat → Bool) {t : Nat} (a : Reader.hit f t=true) : 8≤t := by
  obtain ⟨_,_,u,h,k,_⟩ := (Reader.atTick ..).mp a
  have l := h.1
  omega

def splice (f : Nat → Bool) (i j t : Nat) :=
  if t<i then f t else f (t+(j-i))

variable {m : Nat} (d : Machine Bool m) (f : Nat → Bool) {i j : Nat}

theorem sameStart (i j : Nat) {k : Nat} (a : k≤i) :
    Shift.state d (splice f i j) k=Shift.state d f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Shift.state,Shift.state,ih (by omega),splice,if_pos (by omega)]

theorem skip (a : i<j) (b : Shift.state d f i=Shift.state d f j) (n : Nat) :
    Shift.hit d (splice f i j) (i+n)=Shift.hit d f (j+n) := by
  have x (t : Nat) : splice f i j (i+t)=f (j+t) := by
    rw [splice,if_neg (by omega),show i+t+(j-i)=j+t by omega]
  have h (t : Nat) : Shift.state d (splice f i j) (i+t)=Shift.state d f (j+t) := by
    induction t with
    | zero => exact (sameStart d f i j (Nat.le_refl _)).trans b
    | succ t ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,Shift.state,Shift.state,ih,x]
  rw [Shift.hit,Shift.hit,h,x]

theorem minimal (a : ∀f t,Shift.hit d f t=Reader.hit f t) : 9≤m := by
  apply Triad.numbers (fun k => (Shift.state d shortest k).val) _ _
  · exact fun _ _ => (Shift.state d shortest _).isLt
  have different {i j : Nat} (u : i<j) (v : j<9)
      (h : (Shift.state d shortest i).val=(Shift.state d shortest j).val) : False := by
    have b := skip d shortest u (Fin.ext h) (8-j)
    rw [a,a,Nat.add_sub_of_le (by omega : j≤8),firstHit] at b
    have := notBefore _ b
    omega
  intro i j k l e
  rcases Nat.lt_trichotomy i j with y|y|y
  · exact False.elim (different y l e)
  · exact y
  exact False.elim (different y k e.symm)

end Rule30.TrackPairRead.Nine
