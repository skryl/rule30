import Rule30.TwoSixValveMuxSlots

/-!
Two ordered substeps per physical tick fit the added wiring
inside the original latency. The parity of the virtual slot
selects a substep. At most one level above the first two can
need a read during that substep.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def slot (j : Nat) := skew j/2
def side (j : Nat) := skew j%2
def hold (j : Nat) := slot (j+1)-slot j
def pad (j : Nat) := j-slot j

theorem split (i : Nat) : 2*slot i+side i=skew i := Nat.div_add_mod ..
theorem fits (i : Nat) : slot i≤i := by have := upper i;unfold slot;omega
theorem two (i : Nat) : side i<2 := Nat.mod_lt _ (by decide)
theorem delay (i : Nat) : slot i+hold i=slot (i+1) := by
  have := (distinct (show i<i+1 by omega)).1
  unfold hold slot;omega

theorem paired (i : Nat) (h : hold i=0) : side i=0 ∧ side (i+1)=1 := by
  have a := (distinct (show i<i+1 by omega)).1
  unfold hold slot at h
  unfold side
  omega

def phase (s : Board) (a j : Nat) := Pipe.input s (a+slot j) j

def Locked (s : Board) (r : Tape) (i a : Nat) :=
  ∀ j<i, phase s a j=r j

variable {s : Board} {r : Tape} {a b i j : Nat}

theorem fixed (h : Calibrated s) (l : j<i) (a k : Nat) :
    phase s (a+2^i*k) j=phase s a j := by
  rw [phase,phase,show a+2^i*k+slot j=a+slot j+2^i*k by omega]
  have g := h.rays.right i (a+slot j) k (h.rays.earlier l)
  rw [Nat.one_mul] at g
  exact g

theorem invert (h : Calibrated s) (a i : Nat) :
    phase s (a+2^i) i≠phase s a i := by
  rw [phase,phase,show a+2^i+slot i=a+slot i+2^i by omega]
  have g := (h.rays.shift i (a+slot i)).1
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
      rw [t,fixed h (Nat.lt_succ_self _)] at e
      exact False.elim (invert h a i e)
    rintro ⟨d,rfl⟩ j l
    rw [fixed h l,g j l]

theorem exclusive (h : 2≤i) (l : i<j) (u : side i=side j)
    (e : a+slot i=b+slot j) (x : 2^i ∣ a) (y : 2^j ∣ b) : False := by
  have f := split i
  have g := split j
  exact separated h l (a:=2*a) (b:=2*b) (by omega)
    (Nat.dvd_mul_left_of_dvd x _) (Nat.dvd_mul_left_of_dvd y _)

end Rule30.Two.Six.Valve.Mux
