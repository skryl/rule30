import Rule30.ReturnProgram
import Rule30.TwoExpandEcho

/-!
Check a finite western tape prefix by moving FORWARD through a
backward-generated script. This avoids reducing large nested
inverse recurrences in the kernel.
-/
namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

abbrev Check := Nat → Nat → Bool

def Matches (y : Tape) (w z : Nat) :=
  ∀ i, i<w → z.testBit i=y i

def Sound (c : Check) (y : Tape) := ∀ w z, c w z=true → Matches y w z

def endCheck : Check := fun w _ => decide (w=0)

theorem stop (y : Tape) : Sound endCheck y := by
  simp [Sound,endCheck,Matches]
  omega

def west (z : Nat) (r : Bool) := (z <<< 1) ||| r.toNat

def shift (z : Nat) (r : Bool) :=
  (z >>> 1) ^^^ (z ||| west z r)

theorem low (z : Nat) (r : Bool) : (west z r).testBit 0=r := by
  cases r <;> simp [west,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem rest (z : Nat) (r : Bool) (i : Nat) :
    (west z r).testBit (i+1)=z.testBit i := by
  have f : r.toNat<2^(i+1) := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i+1 by omega)
    cases r <;> simp <;> omega
  simp [west,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow f]

def one (q : Bool×Bool) (c : Check) : Check :=
  fun w z => w==0 || ((z.testBit 0==q.1) && c (w-1) (shift z q.2))

theorem pair {q : Bool×Bool} (a : z.testBit 0=q.1) (u : Matches y w (shift z q.2))
    (i : Nat) (l : i≤w) : Latched.pairs y q i=(z.testBit i,(west z q.2).testBit i) := by
  induction i with
  | zero => rw [Latched.pairs,a,low]
  | succ i ih =>
    rw [Latched.pairs,ih (by omega),←u i l,rest]
    change (localRule _ _ _,_)=_
    simp [localRule,shift,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.add_comm 1 i,Bool.xor_assoc]

variable {c : Check}

theorem one_ok (q : Bool×Bool) (u : Sound c y) :
    Sound (one q c) (fun i => (Latched.pairs y q i).1) := by
  intro w z h i l
  simp only [one,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with e|⟨a,d⟩
  · omega
  change _=(Latched.pairs y q i).1
  rw [pair a (u _ _ d) i (by omega)]

def emit : Script → Check → Check
  | [],c => c
  | q::s,c => one q (emit s c)

theorem emit_ok (s : Script) (u : Sound c y) : Sound (emit s c) (code y s) := by
  induction s with
  | nil => exact u
  | cons q s ih => exact one_ok q ih

def pin (b : Bool) (c : Check) : Check :=
  fun w z => w==0 || ((z.testBit 0==b) && c (w-1) (z >>> 1))

theorem pin_ok (b : Bool) (u : Sound c y) : Sound (pin b c) (push b y) := by
  intro w z h i l
  simp only [pin,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with e|⟨a,d⟩
  · omega
  cases i with
  | zero => exact a
  | succ i =>
    have v := u _ _ d i (by omega)
    rwa [Nat.testBit_shiftRight,Nat.add_comm] at v

def prepend : List Bool → Check → Check
  | [],c => c
  | b::s,c => pin b (prepend s c)

theorem prepend_ok (s : List Bool) (u : Sound c y) : Sound (prepend s c) (place y s) := by
  induction s with
  | nil => exact u
  | cons q s ih => exact pin_ok q ih

def skipOne (c : Check) : Check := fun w z => c (w+1) (west z true)

theorem skipOne_ok (u : Sound c y) : Sound (skipOne c) (skip y) := by
  intro w z h i l
  have a := u _ _ h (i+1) (by omega)
  rwa [rest] at a

end Rule30.Two.Expand.Signal
