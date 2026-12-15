import Rule30.TwoSixValveGridHeader

/-!
A cascade of staggered equality tests on live Rule 30 rays.
The phase captured on ray j at time a+j can test a simultaneous
return to time a, even though each stage adds one tick.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def input (s : Board) (t : Nat) : Tape := fun j => run s.row t (s.tap j+↑t)

def capture (s : Board) (a : Nat) : Tape := fun j => input s (a+j) j

def Locked (s : Board) (r : Tape) (i a : Nat) :=
  ∀ j<i, capture s a j=r j

variable {s : Board} {j i a b k : Nat} {r : Tape}

theorem read (h : Calibrated s) (t j : Nat) : input s t j=(s.after t).read j := by
  rw [Board.read,h.stable]
  rfl

theorem preserve (h : Calibrated s) (l : j<i) (a k : Nat) :
    capture s (a+2^i*k) j=capture s a j := by
  rw [capture,capture,show a+2^i*k+j=a+j+2^i*k by omega]
  have g := h.rays.right i (a+j) k (h.rays.earlier l)
  rw [Nat.one_mul] at g
  exact g

theorem invert (h : Calibrated s) (a i : Nat) :
    capture s (a+2^i) i≠capture s a i := by
  rw [capture,capture,show a+2^i+i=a+i+2^i by omega]
  have g := (h.rays.shift i (a+i)).1
  rw [Nat.one_mul] at g
  exact g

theorem aligned (h : Calibrated s) (g : Locked s r i a) (k : Nat) :
    Locked s r i (a+k) ↔ 2^i ∣ k := by
  induction i with
  | zero => exact ⟨fun _ => Nat.one_dvd _,fun _ _ l => by omega⟩
  | succ i ih =>
    constructor
    · intro u
      obtain ⟨v,rfl⟩ := (ih (fun j l => g j (by omega))).mp (fun j l => u j (by omega))
      have e := (u i (by omega)).trans (g i (by omega)).symm
      rcases Nat.mod_two_eq_zero_or_one v with m|m
      · obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero m
        exact ⟨d,by rw [Nat.pow_succ,Nat.mul_assoc]⟩
      have t : a+2^i*v=(a+2^i)+2^(i+1)*(v/2) := by
        conv => lhs;rhs;rhs;rw [show v=1+2*(v/2) by omega]
        rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,←Nat.add_assoc]
      rw [t,preserve h (Nat.lt_succ_self _)] at e
      exact False.elim (invert h a i e)
    rintro ⟨d,rfl⟩ j l
    rw [preserve h l,g j l]

theorem stable (h : Calibrated s) (g : Locked s r i a) (d : 2^i ∣ k) :
    Locked s r i (a+k) := (aligned h g k).mpr d

/-- Previous phases stay in place. The next three cells are
populated by the live stream at b+i through b+i+2. -/
def extend (s : Board) (r : Tape) (i b : Nat) : Tape :=
  fun j => if j<i then r j else if j<i+3 then capture s b j else false

theorem extended (g : Locked s r i b) :
    Locked s (extend s r i b) (i+3) b := by
  intro j l
  unfold extend
  split
  · exact g j (by assumption)
  rfl

end Rule30.Two.Six.Valve.Pipe
