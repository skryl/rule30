import Rule30.SuccinctWestProfiles

/-! The finite lane calculation recovers all possible 16-cell
windows of a wave, and the explicit examples are distinct. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def reference (n : Nat) := bank (fun i => if member n (↑i) then ones side else 0) 16

def found (n : Nat) :=
  (diff (states 33) (reference n) 16 ^^^ ones side) &&& ones side

def catalog : Nat → Nat
  | 0 => 0
  | n+1 => catalog n ||| found n

theorem full : catalog 205=ones side := by decide +kernel

theorem locate {j : Nat} (l : j<side) (n : Nat) (e : (catalog n).testBit j=true) :
    ∃m<n,Window (member m) 0 (states 33) j := by
  induction n with
  | zero => simp [catalog] at e
  | succ n ih =>
    rw [catalog,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with v|v
    · obtain ⟨m,h,a⟩ := ih v
      exact ⟨m,by omega,a⟩
    refine ⟨n,by omega,?_⟩
    have d : (diff (states 33) (reference n) 16).testBit j=false := by
      simpa [found,Nat.testBit_and,Nat.testBit_xor,l] using v
    intro i a
    rw [same d i a,reference,bankBit _ l _ _ a,Int.zero_add]
    cases h : member n (↑i) <;> simp [l]

theorem covers {j : Nat} (l : j<side) :
    ∃m<205,Window (member m) 0 (states 33) j :=
  locate l _ (by rw [full,ones_bit,decide_eq_true l])

def label (n : Nat) := word (member n) 0 16

def seen : Nat → Nat
  | 0 => 0
  | n+1 => seen n ||| (1 <<< label n)

def unique : Nat → Bool
  | 0 => true
  | n+1 => unique n && !(seen n).testBit (label n)

theorem unique_table : unique 205=true := by decide +kernel

theorem present (i n : Nat) (l : i<n) : (seen n).testBit (label i)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i<n
    · exact .inl (ih h)
    right
    rw [show i=n by omega,Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp

theorem earlier_label {i j n : Nat} (a : i<j) (b : j<n)
    (u : unique n=true) : label i≠label j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unique,Bool.and_eq_true] at u
    by_cases h : j<n
    · exact ih h u.1
    intro e
    have p := present i n (by omega)
    rw [e,show j=n by omega] at p
    simp [p] at u

theorem distinct {i j : Fin 205} (h : member i.val=member j.val) : i=j := by
  have e : label i.val=label j.val := congrArg (fun x => word x 0 16) h
  by_cases l : i.val<j.val
  · exact False.elim (earlier_label l j.isLt unique_table e)
  by_cases r : j.val<i.val
  · exact False.elim (earlier_label r i.isLt unique_table e.symm)
  exact Fin.ext (by omega)

end Rule30.Succinct.West.Wave
