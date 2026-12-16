import Rule30.CopperGuardThreadAge

/-!
Simultaneous calibration using one odd multiplier. The entire
table of possible locations is calibrated before the actual slot
or data bit is supplied. No source evolution is evaluated.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Queue.Fast (Clock)
open GuardBatch (read bias)

def bump (s j : Nat) (b : Bool) := 2^(rank s+1-order j b)
def phase (c : Clock) (s j : Nat) (b : Bool) (p : Nat) :=
  read c (rank s) (bias c (rank s)+p*delta s j b)
def choose (c : Clock) (s j : Nat) (b : Bool) (p : Nat) :=
  if phase c s j b p=(!b) then p else p+bump s j b

variable (c : Clock) (s j : Nat) (b : Bool)

theorem bound (h : j≤s) : order j b+2≤rank s+1 := by
  unfold order rank meet line choice test
  cases b <;> simp [Bool.toNat] <;> omega

theorem adjust (h : j≤s) (i : Nat) (v : Bool) (p z : Nat)
    (e : delta s i v=2^order j b*z) :
    phase c s i v (p+bump s j b)=(phase c s i v p ^^ decide (z%2=1)) := by
  have a := bound s j b h
  have f : bump s j b*delta s i v=2^(rank s+1)*z := by
    rw [bump,e,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [phase,phase,Nat.add_mul,f,←Nat.add_assoc,GuardBatch.read,Nat.add_right_comm,c.stride]
  rfl

theorem correct (h : j≤s) (p : Nat) : phase c s j b (choose c s j b p)=(!b) := by
  obtain ⟨z,e⟩ := (ages s j h b).2
  rw [choose]
  split
  · assumption
  rename_i a
  rw [adjust _ _ _ _ h _ _ _ _ e,show (1+2*z)%2=1 by omega]
  simp only [decide_true,Bool.xor_true]
  exact congrArg (!·) (Bool.eq_not_of_ne a) |>.trans (Bool.not_not _)

theorem preserve (h : j≤s) (i : Nat) (v : Bool) (u : i≤s)
    (l : order j b<order i v) (p : Nat) :
    phase c s i v (choose c s j b p)=phase c s i v p := by
  obtain ⟨z,e⟩ := (ages s i u v).2
  let d := order i v-(order j b+1)
  have f : delta s i v=2^order j b*(2*(2^d*(1+2*z))) := by
    rw [e,show order i v=order j b+1+d by unfold d;omega,Nat.pow_add _ _ d,
      Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  rw [choose]
  split
  · rfl
  rw [adjust _ _ _ _ h _ _ _ _ f]
  simp

theorem oddChoice (h : j≤s) {p : Nat} (e : p%4=1) : choose c s j b p%4=1 := by
  have a := bound s j b h
  rw [choose]
  split
  · exact e
  rw [bump,show rank s+1-order j b=2+(rank s+1-order j b-2) by omega,
    Nat.pow_add _ 2,show 2^2=4 by decide]
  omega

def tune : Nat → Nat
  | 0 => 1
  | t+1 =>
    let u := s-t
    choose c s u false (choose c s u true (tune t))

theorem proper (i : Nat) (v : Bool) (l : j<i) : order j b<order i v := by
  unfold order line choice
  cases b <;> cases v <;> simp [Bool.toNat] <;> omega

theorem tuned (t : Nat) (h : t≤s+1) :
    tune c s t%4=1 ∧ ∀ i, s+1-t≤i → i≤s → ∀ v, phase c s i v (tune c s t)=(!v) := by
  induction t with
  | zero => exact ⟨rfl,fun i l a => False.elim (by omega)⟩
  | succ t ih =>
    obtain ⟨e,g⟩ := ih (by omega)
    let u := s-t
    have a : u≤s := Nat.sub_le _ _
    rw [tune]
    refine ⟨oddChoice _ _ _ _ a (oddChoice _ _ _ _ a e),?_⟩
    intro i l b v
    by_cases o : i=u
    · subst i
      cases v
      · exact correct _ _ _ _ a _
      rw [preserve _ _ _ _ a _ _ a (by simp [order,Bool.toNat])]
      exact correct _ _ _ _ a _
    have k : u<i := by unfold u at *;omega
    rw [preserve _ _ _ _ a _ _ b (proper _ _ _ _ k),
      preserve _ _ _ _ a _ _ b (proper _ _ _ _ k)]
    exact g i (by unfold u at *;omega) b v

end Rule30.Copper.GuardThread
