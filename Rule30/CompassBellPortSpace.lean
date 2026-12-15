import Rule30.CompassBellPortPulse

/-!
Travel between addresses during an append. Every higher address
inside the tape has room on both sides of a launch. The proof uses
the positive six-bit pop costs and the uniform upper bound thirteen.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)

theorem room (j : Nat) : 4*j+32≤size j := by
  induction j with
  | zero => decide
  | succ j ih => rw [grow];omega

theorem bigger {a b : Nat} (h : a≤b) : size a≤size b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · simp [e]
    have r := ih (by omega)
    rw [grow]
    omega

variable (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem budget :
    size j≤pop p j b w ∧ pop p j b w≤13*size j := by
  have h := charge p j b w.head?
  dsimp only at h
  rw [pop,Nat.mul_comm 13]
  exact ⟨Nat.le_mul_of_pos_right _ h.1,Nat.mul_le_mul_left _ h.2.1⟩

theorem end_bounds :
    size (j+w.length)+size j≤date p j w ∧ date p j w≤2*size (j+w.length) := by
  induction w generalizing j with
  | nil => rw [timed,body,List.length_nil,Nat.add_zero];omega
  | cons b w ih =>
    have a := advance p j b w
    have r := budget p j b w
    have f := ih (j+1)
    rw [grow] at f
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega]
    omega

theorem gap (a : Nat) (l : j<a) (u : a≤j+w.length) :
    ∃ q, size a*q+(a+1)+size j<date p j w ∧ date p j w+(a+1)<size a*(q+1) := by
  induction w generalizing j with
  | nil => rw [List.length_nil] at u;omega
  | cons b w ih =>
    have z := advance p j b w
    have c := budget p j b w
    rw [List.length_cons] at u
    by_cases r : a=j+1
    · subst a
      refine ⟨body p (j+1) w,?_⟩
      have h := room j
      rw [timed p (j+1),Nat.mul_add,Nat.mul_one] at z
      rw [Nat.mul_add,Nat.mul_one]
      have e := grow j
      omega
    obtain ⟨q,m,n⟩ := ih (j+1) (by omega) (by omega)
    rw [grow] at m
    exact ⟨q,by omega⟩

theorem between {a q t : Nat} (lo : size a*q<t) (hi : t<size a*(q+1)) :
    ¬Hit a t := by
  intro h
  obtain ⟨k,rfl⟩ := Nat.dvd_trans (Nat.dvd_mul_left (size a) 13) h
  rw [Nat.mul_lt_mul_left (positive a)] at lo hi
  omega

theorem small {a t : Nat} (h : 0<t) (e : t<13*size a) : ¬Hit a t :=
  fun d => Nat.not_le_of_lt e (Nat.le_of_dvd h d)

theorem outward {a t : Nat} (l : j<a) (lo : date p j w≤t)
    (hi : t≤date p j w+(a+1)) : ¬Hit a t := by
  by_cases r : a≤j+w.length
  · obtain ⟨q,u,v⟩ := gap p j w a l r
    exact between (q:=q) (by omega) (by omega)
  have b := bigger (show j+w.length≤a by omega)
  have e := end_bounds p j w
  have g := positive j
  have u := room a
  exact small (by omega) (by omega)

theorem inward {a t : Nat} (l : j<a) (r : a≤j+w.length)
    (lo : date p j w≤t+(a+1)) (hi : t≤date p j w) : ¬Hit a t := by
  obtain ⟨q,u,v⟩ := gap p j w a l r
  exact between (q:=q) (by omega) (by omega)

theorem before {t : Nat} (h : t+1=date p j w) : ¬Hit j t := by
  rw [timed,Nat.mul_add,Nat.mul_one] at h
  have a := room j
  exact between (q:=body p j w) (by omega) (by rw [Nat.mul_add,Nat.mul_one];omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
