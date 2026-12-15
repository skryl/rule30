import Rule30.TwoExpandSignalTrain

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

def test (a : Bool) : Mode := if a then .flip else .set

/-- Prefix of a fixed strip of equal-duration control bits. -/
def strip (f : Nat → Bool) : Nat → Scripted → Scripted
  | 0,r => r
  | n+1,r => strip f n (test (f n)::r)

def value (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => !(f n && value f n)

theorem test_eq (a b : Bool) : (cmd (test a)).act b=(!(a && b)) := by
  cases a <;> cases b <;> rfl

theorem strip_spec (f : Nat → Bool) (n t : Nat) (r : Scripted) (h : peek r≠.hold) :
    Hit (strip f n r) true t ↔ ∃ i, t=177*n+i ∧ Hit r (value f n) i := by
  induction n generalizing r with
  | zero => simp [strip,value]
  | succ n ih =>
    rw [strip,ih _ (by cases p : f n <;> simp [test,peek])]
    have a : (cmd (test (f n))).ticks=177 := by cases f n <;> rfl
    constructor
    · rintro ⟨i,d,v⟩
      rw [Hit,test_eq,a,or_iff_right (by simp [h])] at v
      obtain ⟨j,q,p⟩ := v
      exact ⟨j,by omega,p⟩
    rintro ⟨j,v,l⟩
    refine ⟨177+j,by omega,?_⟩
    rw [Hit,test_eq,a]
    exact Or.inr ⟨j,rfl,l⟩

def program (f : Nat → Bool) (n k : Nat) := strip f n (.flip :: duet k)

theorem output (f : Nat → Bool) (n k t : Nat) :
    Hit (program f n k) true t ↔
    (t=177*(n+1) ∧ value f n=false) ∨
    (t=177*(n+1)+177*179+179*(k+1) ∧ value f n=true) := by
  have e (z : Bool) : (cmd .flip).act z=(!z) := by cases z <;> rfl
  have a : peek (duet k)=.flip := rfl
  rw [program,strip_spec _ _ _ _ (by simp [peek])]
  simp only [Hit,a,e,show (cmd .flip).ticks=177 from rfl,dates]
  constructor
  · rintro ⟨j,p,q⟩
    rcases q with ⟨_,_,v,_⟩|⟨i,h,r⟩
    · contradiction
    rcases r with ⟨v,o⟩|⟨v,o⟩
    · exact Or.inl ⟨by omega,by simpa using o⟩
    exact Or.inr ⟨by omega,by simpa using o⟩
  rintro (⟨v,o⟩|⟨v,o⟩)
  · exact ⟨177,by omega,Or.inr ⟨0,rfl,Or.inl ⟨rfl,by simp [o]⟩⟩⟩
  exact ⟨177+(177*179+179*(k+1)),by omega,
    Or.inr ⟨_,rfl,Or.inr ⟨rfl,by simp [o]⟩⟩⟩

end Rule30.Two.Expand.Signal
