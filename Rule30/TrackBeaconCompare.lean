import Rule30.TrackBeaconCongruence

/-! A fixed four-label source halts precisely when X exceeds Y.
At every selected modulus there are ordinary compiled rows for
this one program with equal starting phase but opposite answers. -/
namespace Rule30.TrackBeacon.Residue
open Ruler (frame)
set_option Elab.async false

def compare : Fin 4 → Two.Instr (Fin 4) := fun i =>
  match i.val with
  | 0 => .decX 1 2
  | 1 => .decY 0 3
  | 2 => .incX 2
  | _ => .halt

def Stops (c : Two.Config (Fin 4)) := Halts (Two.step compare) (Two.stopped compare) c

theorem next {c : Two.Config (Fin 4)} (h : ¬Two.stopped compare c) :
    Stops c ↔ Stops (Two.step compare c) := by
  constructor
  · rintro ⟨k,e⟩
    cases k with
    | zero => exact False.elim (h e)
    | succ k => exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨k+1,e⟩

theorem trapped (x y : Nat) : ¬Stops ⟨2,x,y⟩ := by
  rintro ⟨k,h⟩
  induction k generalizing x with
  | zero => cases h
  | succ k ih => exact ih (x+1) h

theorem exceeds (x y : Nat) : Stops ⟨0,x,y⟩ ↔ y<x := by
  induction y generalizing x with
  | zero =>
    cases x with
    | zero =>
      rw [next (by intro h;cases h)]
      exact iff_of_false (trapped 0 0) (by decide)
    | succ x =>
      exact iff_of_true ⟨2,rfl⟩ (by omega)
  | succ y ih =>
    rw [next (by intro h;cases h)]
    cases x with
    | zero => exact iff_of_false (trapped 0 (y+1)) (by omega)
    | succ x =>
      change Stops ⟨1,x,y+1⟩ ↔ _
      rw [next (by intro h;cases h),Nat.succ_lt_succ_iff]
      exact ih x

def date (d : Scheme) (x y : Nat) := d.date 4 compare ⟨0,x,y⟩
def seed (d : Scheme) (x y : Nat) := d.seed 4 compare ⟨0,x,y⟩

theorem installed (d : Scheme) (x y : Nat) :
    seed d x y=frame d.origin (date d x y) := d.installed ..

variable {d : Scheme} {m : Nat}

theorem matchPhase (u : Uniform d) (hm : 0<m) (T : Nat) :
    ∃x y,T<x ∧ x<y ∧ date d x x+T<date d y x ∧ date d x x%m=date d y x%m := by
  obtain ⟨a,l,hl,f⟩ := u m hm
  let x := a+T+1
  let b := date d x x+T+1
  let y := x+l*b
  have h : b≤l*b := Nat.le_mul_of_pos_left _ hl
  have r : y≤date d y x := d.large 4 compare ⟨0,y,x⟩
  refine ⟨x,y,by unfold x;omega,Nat.lt_add_of_pos_right (Nat.mul_pos hl (Nat.succ_pos _)),?_,?_⟩
  · have z : b≤y := by unfold y;omega
    unfold b at z
    omega
  exact f 4 compare 0 x x y (by unfold x;omega) (by unfold y x;omega)
    (Nat.add_mul_mod_self_left _ _ _).symm

end Rule30.TrackBeacon.Residue
