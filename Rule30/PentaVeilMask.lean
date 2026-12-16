import Rule30.CompassQueueLaunch

/-! Each data address has an independent physical phase bit. Installation
programs these bits only at the initially occupied addresses. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false

def R : Nat → Nat
  | 0 => 0
  | n+1 => R n + 8^n

def rank (i : Nat) := 3*i+1
def period (i : Nat) := 4*8^i
def base (m : Nat) := 4*R m+1

theorem scale (i : Nat) : 2^(rank i)=2*8^i := by
  rw [rank,Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]

theorem lengths (i : Nat) : 7*R i+1=8^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [R,Nat.pow_succ];omega

theorem large (i : Nat) : 0<period i :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

def off (m i : Nat) := period i - base m % period i

def mask (q : Panel) (m s i : Nat) : Bool :=
  q.stream (s+off m i) (q.tap (rank i))

theorem turn (q : Panel) (m s i : Nat) :
    mask q m (s+2*8^i) i=(!mask q m s i) := by
  rw [mask,mask,Nat.add_right_comm,←scale,←Nat.mul_one (2^(rank i)),q.stride]
  simp

theorem kept (q : Panel) (m s i j : Nat) (h : i<j) :
    mask q m (s+2*8^j) i=mask q m s i := by
  rw [mask,mask,Nat.add_right_comm,←scale,←Nat.mul_one (2^(rank j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank;omega))

def fit (q : Panel) (w : List Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let s := fit q w i
    if mask q w.length s i=w.getD i false then s else s+2*8^i

def install (q : Panel) (w : List Bool) := fit q w w.length

theorem fits (q : Panel) (w : List Bool) (k : Nat) :
    fit q w k ≤ 2*R k ∧
      ∀ i<k, mask q w.length (fit q w k) i = w.getD i false := by
  induction k with
  | zero => simp [R,fit]
  | succ k ih =>
    have hp := Nat.pow_pos (a:=8) (by decide) (n:=k)
    rw [R,fit]
    split
    · rename_i g
      refine ⟨by omega,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
      · exact g
      · exact ih.2 _ a
    · rename_i g
      refine ⟨by omega,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
      · rw [turn]
        exact (Bool.eq_not_of_ne (Ne.symm g)).symm
      · rw [kept q _ _ i k a]
        exact ih.2 _ a

theorem calibrated (q : Panel) (w : List Bool) (i : Nat) (h : i<w.length) :
    mask q w.length (install q w) i=w[i] := by
  rw [install,(fits q w w.length).2 i h,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem bounded (q : Panel) (w : List Bool) : install q w ≤ 2*R w.length :=
  (fits q w w.length).1

theorem injective (q : Panel) {w v : List Bool} (l : w.length=v.length)
    (e : install q w=install q v) : w=v := by
  apply List.ext_getElem l
  intro i hi hj
  rw [←calibrated q w i hi,←calibrated q v i hj,e,l]

end Rule30.Penta.Veil
