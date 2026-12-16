import Rule30.ForwardLoomTrioGap

/-! Two fixed updates, chosen by the bit alone. Neither the
command number nor any source phase is an input to the latch. -/
namespace Rule30.ForwardLoom.Trio
open Spur (Bits Meter residue)
set_option Elab.async false

def initial : Meter := some (residue 6,false)

def change : Meter → Bool → Meter
  | none,_ => none
  | some (r,a),false => some (r+1,a)
  | some (r,a),true => if r=1 then (if a then none else some (0,true))
                       else some (0,false)

def read (b : Bits) : Nat → Meter
  | 0 => initial
  | k+1 => change (read b k) (b k)

variable {b : Bits} {k : Nat}

theorem absorbs (d : Bool) : change none d=none := by cases d <;> rfl

theorem stays (h : read b k=none) {n : Nat} (e : k≤n) : read b n=none := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction j with
  | zero => exact h
  | succ j ih => rw [Nat.add_succ,read,ih,absorbs]

open scoped Classical in
noncomputable def expect (b : Bits) (k : Nat) : Meter :=
  if seen b k then none else some (residue (lag b k),decide (armed b k))

theorem exact (s : Spaced b) (k : Nat) : read b k=expect b k := by
  classical
  induction k with
  | zero =>
    have u : ¬seen b 0 := by rintro ⟨i,l,_⟩;omega
    have v : ¬armed b 0 := by rintro ⟨i,_,_,l,_⟩;omega
    rw [expect,if_neg u,decide_eq_false v]
    rfl
  | succ k ih =>
    rw [read,ih]
    cases h : b k with
    | false =>
      simp only [expect,seen_low h,armed_low h,lag,h,Bool.false_eq_true,↓reduceIte,←Spur.increment]
      by_cases d : seen b k <;> simp [d,change]
    | true =>
      by_cases d : seen b k
      · simp [expect,seen_high s h,d,change]
      by_cases m : residue (lag b k)=1 <;> by_cases a : armed b k <;>
        simp [expect,seen_high s h,armed_high s h,h,d,m,a,lag,change,show residue 0=0 by decide]

theorem matched (s : Spaced b) (k : Nat) : read b k=none ↔ seen b k := by
  rw [exact s,expect]
  split <;> simp_all

theorem occurrence (s : Spaced b) : (∃k,read b k=none) ↔ ∃j,triple b j := by
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨i,_,t⟩ := (matched s k).mp g
    exact ⟨i,t⟩
  rintro ⟨j,t⟩
  exact ⟨j+21,(matched s _).mpr ⟨j,by omega,t⟩⟩

end Rule30.ForwardLoom.Trio
