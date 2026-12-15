import Rule30.TwoExpandSignalMinsky

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

/-! Inserting a finite destination label into the pulse date.
The radix preserves both the odd/even and the three-phase tests. -/
namespace Key
variable {m : Nat}

def radix (m : Nat) := 6*m+1

def pack (q : Fin m) (n : Nat) := radix m*n+q.val

def firstSlot (n : Nat) : Instr (Fin m) → Nat
  | .decX u _ => 15*(radix m*n)+6*u.val
  | .decY u _ => 10*(radix m*n)+6*u.val
  | _ => 3*n

def lastSlot (q : Fin m) (n : Nat) : Instr (Fin m) → Nat
  | .decX _ v | .decY _ v => 30*(radix m*n)+6*v.val
  | .incX u => 12*(radix m*n)+6*u.val
  | .incY u => 18*(radix m*n)+6*u.val
  | .halt => 6*(radix m*n)+6*q.val

def pattern : Instr (Fin m) → Nat → Bool
  | .decX _ _ => fun _ => true
  | .decY _ _ => thirds
  | _ => fun _ => false

def stream (q : Fin m) (n : Nat) (i : Instr (Fin m)) :=
  program (pattern i) (179*firstSlot n i-1) (177*(lastSlot q n i-firstSlot n i-1)-1)

def short (n : Nat) : Instr (Fin m) → Bool
  | .decX _ _ => decide (n%2=0)
  | .decY _ _ => decide (n%3=0)
  | _ => false

theorem room (q : Fin m) (i : Instr (Fin m)) (l : 0<n) :
    0<firstSlot n i ∧ firstSlot n i+2≤lastSlot q n i := by
  have a : m≤m*n := Nat.le_mul_of_pos_right m l
  cases i <;> simp only [firstSlot,lastSlot,radix,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] <;>
    omega

theorem x_phase (u : Fin m) (l : 0<n) :
    (179*(15*(radix m*n)+6*u.val)-1)%2=0 ↔ n%2≠0 := by
  simp only [radix,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem y_phase (u : Fin m) (l : 0<n) :
    (179*(10*(radix m*n)+6*u.val)-1)%3≠2 ↔ n%3≠0 := by
  simp only [radix,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem verdict (i : Instr (Fin m)) (l : 0<n) :
    value (pattern i) (179*firstSlot n i-1)=(!short n i) := by
  cases i with
  | decX u v =>
    rw [pattern,firstSlot,by_two,short]
    simp [x_phase u l]
  | decY u v =>
    rw [pattern,firstSlot,by_three,short]
    simp [y_phase u l]
  | halt | incY _ | incX _ => simp [pattern,always,short]

theorem choice (q : Fin m) (i : Instr (Fin m)) (l : 0<n) :
    result (stream q n i) true=short n i := by
  rw [stream,returned,verdict _ l,Bool.not_not]

def slot (q : Fin m) (n : Nat) (i : Instr (Fin m)) :=
  if short n i then firstSlot n i else lastSlot q n i

theorem report (q : Fin m) (i : Instr (Fin m)) (l : 0<n) (t : Nat) :
    Hit (stream q n i) true t ↔ t=177*179*slot q n i := by
  have h := room q i l
  rw [stream,output,verdict _ l,slot]
  cases short n i <;> simp <;> omega

theorem size (q : Fin m) (i : Instr (Fin m)) (l : 0<n) :
    elapsed (stream q n i)=177*179*lastSlot q n i+177 := by
  have h := room q i l
  rw [stream,duration]
  omega

end Key

end Rule30.Two.Expand.Signal
