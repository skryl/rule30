import Rule30.TwoExpandSignalTrace

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

theorem flips (r : Scripted) (d : peek r=.hold) (k t : Nat) :
    Hit (copies .flip (k+1) r) b t ↔
      (t=177*k ∧ turnBit k b=true) ∨
      ∃ i, t=177*(k+1)+i ∧ Hit r (turnBit (k+1) b) i := by
  have e (z : Bool) : (cmd .flip).act z=(!z) := by cases z <;> rfl
  induction k generalizing b t with
  | zero =>
    rw [grow,show copies .flip 0 r=r from rfl,Hit,e,d]
    simp [turnBit,show (cmd .flip).ticks=177 from rfl]
  | succ k ih =>
    have g : peek (copies .flip (k+1) r)=.flip := by rw [grow];rfl
    rw [grow,Hit,e,g,or_iff_right (by simp),show (cmd .flip).ticks=177 from rfl]
    constructor
    · rintro ⟨j,h,v⟩
      have z := (ih j).mp v
      rw [alternate,alternate] at z
      rcases z with ⟨p,q⟩|⟨i,a,q⟩
      · exact Or.inl ⟨by omega,q⟩
      exact Or.inr ⟨i,by omega,q⟩
    intro h
    refine ⟨t-177,?_,?_⟩
    · rcases h with ⟨p,_⟩|⟨_,p,_⟩ <;> omega
    apply (ih _).mpr
    rw [alternate,alternate]
    rcases h with ⟨p,q⟩|⟨i,a,q⟩
    · exact Or.inl ⟨by omega,q⟩
    exact Or.inr ⟨i,by omega,q⟩

def duet (k : Nat) := Mode.flip :: copies .hold (k+1) (copies .flip 179 [])

theorem dates (k t : Nat) :
    Hit (duet k) b t ↔ (t=0 ∧ b=true) ∨ (t=177*179+179*(k+1) ∧ b=false) := by
  have e : (cmd .flip).act b=(!b) := by cases b <;> rfl
  have d : peek (copies .hold (k+1) (copies .flip 179 []))=.hold := by rw [grow];rfl
  rw [duet,Hit,e,d,show (cmd .flip).ticks=177 from rfl]
  simp only [true_and,waits,flips [] rfl 178,Hit,turnBit]
  constructor
  · rintro (h|⟨i,a,j,q,h⟩)
    · exact Or.inl h
    simp at h
    exact Or.inr ⟨by omega,h.2⟩
  rintro (h|⟨p,h⟩)
  · exact Or.inl h
  exact Or.inr ⟨179*(k+1)+177*178,by omega,177*178,rfl,Or.inl ⟨rfl,by simp [h]⟩⟩

end Rule30.Two.Expand.Signal
