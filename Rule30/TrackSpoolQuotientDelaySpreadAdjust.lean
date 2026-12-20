import Rule30.TrackSpoolQuotientDelaySpreadSpace

/-!
Align the data-independent part of the pulse time with the period of
every requested tap. Each group of 68 uncharged slots contributes
exactly 6467 cycles of the carrier. Its oddness permits lifting the
alignment one binary place at a time. No control bit is consulted.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500

def lift (A : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => let k := lift A i
           if (A+6467*k)%2^(i+1)=0 then k else k+2^i

theorem lifted (A n : Nat) : lift A n<2^n ∧ 2^n ∣ A+6467*lift A n := by
  induction n with
  | zero => exact ⟨by rw [lift];decide,by simp⟩
  | succ i ih =>
    obtain ⟨b,k,e⟩ := ih
    rw [lift]
    split
    · rename_i h
      exact ⟨by rw [Nat.pow_succ];omega,Nat.dvd_iff_mod_eq_zero.mpr h⟩
    rename_i h
    have odd : k%2=1 := by
      apply Classical.byContradiction
      intro c
      have s : k=2*(k/2) := by omega
      apply h
      rw [e,s,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_right]
    refine ⟨by rw [Nat.pow_succ];omega,⟨k/2+3234,?_⟩⟩
    rw [Nat.mul_add,←Nat.add_assoc,e,Nat.pow_succ,Nat.mul_assoc,
      show 2*(k/2+3234)=k+6467 by omega,Nat.mul_add,Nat.mul_comm 6467]

def align (v : Code) (n : Nat) := v++List.replicate (68*lift (Pace.age v) n) (0,false)

theorem append (v : Code) (k : Nat) :
    let u := v++List.replicate (68*k) (0,false)
    Pace.age u=Pace.age v+6467*k ∧ Pace.Halve.value u=Pace.Halve.value v ∧
    Pace.width (Pace.pack u)=Pace.width (Pace.pack v)+8649*(68*k) := by
  let y : Code := List.replicate (68*k) (0,false)
  let u := v++y
  have b : bound u=bound v := by rw [show u=v++y by rfl,(add v y).2.2.2.1, (blank _).1,Nat.add_zero]
  have g : sum u=sum v := by rw [show u=v++y by rfl,(add v y).2.2.2.2.1, (blank _).2,Nat.add_zero]
  have l : u.length=v.length+68*k := by rw [List.length_append,List.length_replicate]
  have r : Pace.padding u=Pace.padding v := by
    rw [Pace.padding,Pace.padding,Pace.base,Pace.base,b,l]
    omega
  have a := (Pace.dimensions u).1
  have c := (Pace.dimensions v).1
  rw [Pace.base,(Pace.size u).1,(Pace.size u).2.2,b,l,r] at a
  rw [Pace.base,(Pace.size v).1,(Pace.size v).2.2] at c
  change Pace.age u=_ ∧ Pace.Halve.value u=_ ∧ Pace.width (Pace.pack u)=_
  rw [Pace.Halve.value,Pace.Halve.value,b,g,(Pace.dimensions u).2.2.1,
      (Pace.dimensions v).2.2.1,b,l,r]
  exact ⟨by omega,rfl,by omega⟩

theorem neutral (v : Code) (n : Nat) :
    2^n ∣ Pace.age (align v n) ∧ Pace.Halve.value (align v n)=Pace.Halve.value v := by
  have e := append v (lift (Pace.age v) n)
  exact ⟨e.1.symm ▸ (lifted (Pace.age v) n).2,e.2.1⟩

end Rule30.TrackSpool.Quotient.Delay.Spread
