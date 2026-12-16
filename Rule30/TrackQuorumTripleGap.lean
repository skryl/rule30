import Rule30.TrackQuorumTripleState

/-! Only the first copy can report. Every report is on a genuine
high reading of a logical data strobe. -/
namespace Rule30.TrackQuorum.Triple
open TrackPairRead.Serial (armed)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {f : Nat → Bool} {t u : Nat}

theorem first (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    fires (copies p f) (a p t)=TrackPairRead.Serial.fires f t := by
  have h := (residues p t).1
  have g := (band p t).2
  have l := (order p t).1
  rw [fires,TrackPairRead.Serial.fires,value f (t:=t) (.inl rfl),
    coast l (entry p f t),aligned]
  cases armed f t <;> cases f t <;> simp only [encode,Bool.false_eq_true,if_false,if_true,
    Bool.false_and,Bool.true_and,Bool.and_false]
  · split at h <;> exact decide_eq_false (by omega)
  split at h
  · rw [decide_eq_true (by omega),decide_eq_true (by omega)]
  rw [decide_eq_false (by omega),decide_eq_false (by omega)]

theorem silent (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    fires (copies p f) (b p t)=false ∧ fires (copies p f) (c p t)=false := by
  have l := order p t
  obtain ⟨d,e,g⟩ := residues p t
  have a₁ : copies p f (a p t)=f t := value f (t:=t) (.inl rfl)
  have b₁ : copies p f (b p t)=f t := value f (t:=t) (.inr (.inl rfl))
  have c₁ : copies p f (c p t)=f t := value f (t:=t) (.inr (.inr rfl))
  rw [fires,fires,b₁,c₁]
  cases h : f t
  · exact ⟨rfl,rfl⟩
  rw [after l.2.1 (a₁.trans h) (gaps p f t).1,
    after l.2.2.1 (b₁.trans h) (gaps p f t).2.1,Bool.true_and,Bool.true_and]
  have k : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases k with k|k|k <;> simp [k] at d e g <;>
    exact ⟨decide_eq_false (by omega),decide_eq_false (by omega)⟩

theorem coincidence (p : CTS.Program) (f : Nat → Bool) (u : Nat) :
    fires (copies p f) u=true ↔ ∃t,u=a p t ∧ TrackPairRead.Serial.fires f t=true := by
  constructor
  · intro h
    have v := (high ((Bool.and_eq_true _ _).mp h).1).1
    let t := index p u
    change day p t u at v
    rcases v with e|e|e
    · exact ⟨t,e,(first p f t).symm.trans ((congrArg (fires (copies p f)) e.symm).trans h)⟩
    · rw [e,(silent p f t).1] at h
      contradiction
    rw [e,(silent p f t).2] at h
    contradiction
  rintro ⟨t,rfl,h⟩
  exact (first p f t).trans h

end Rule30.TrackQuorum.Triple
