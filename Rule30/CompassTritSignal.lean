import Rule30.CompassTritCarry

/-!
Read the zero decision directly from the moving scan's address
list. Each missing run of three consecutive positions before the
last address represents a ternary two. Overlaps count.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target mismatch path)

def absent (js : List Nat) (i : Nat) :=
  decide (i ∉ js ∧ i+1 ∉ js ∧ i+2 ∉ js)

def count (js : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count js i+(absent js i).toNat

def finish (js : List Nat) := js.getLast?.getD 0
def empty (d : Nat) (js : List Nat) := decide (d≤count js (finish js))

theorem last (n : Nat) : finish (path n)=target n := by
  rw [finish,path,Sweep.more,(Sweep.valid _).1,if_neg (by decide)]
  simp

theorem missing {n i : Nat} (v : valid n) (h : i<target n) :
    absent (path n) i=(!mismatch n i) := by
  have z := Sweep.gap h
  have a : i≤target n := by omega
  have b : i+1≤target n := by omega
  rw [Bool.eq_iff_iff,absent,decide_eq_true_eq,Sweep.addresses,Sweep.addresses,Sweep.addresses,and_iff_right a,
    and_iff_right b,Sweep.bits]
  by_cases p : i+2≤target n
  · rw [and_iff_right p]
    have u := v i
    cases f : n.testBit i <;> cases g : n.testBit (i+1) <;>
      cases k : n.testBit (i+2) <;> simp [f,g,k] at z u ⊢
  have x : n.testBit (i+1)=false := by rw [show i+1=target n by omega,(Sweep.valid _).1]
  have u := v i
  cases f : n.testBit i <;> cases k : n.testBit (i+2) <;> simp [f,x,k] at z u ⊢

theorem seen {n : Nat} (v : valid n) {b : Nat} (h : b≤target n) :
    count (path n) b=equalCount n b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [count,equalCount,ih (by omega),missing v (by omega)]

theorem signal {n : Nat} (v : valid n) (d : Nat) :
    empty d (path n)=decide ((registers d n).y=0) := by
  rw [empty,last,seen v (Nat.le_refl _)]
  exact decide_eq_decide.mpr (zeroTest v d).symm

end Rule30.Rotor.Front.Pair.Compass.Trit
