import Rule30.WatchHeadCanalDyadCheck3

/-! One independent event per generated high. The first readout
occurs before the second high has even been written. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad

def Valid (a b p q : Bool) := (p=true → a=false) ∧ (q=true → b=false)

variable (a b p q : Bool)

theorem verified (g : Valid a b p q) : Verified a b p q := by
  unfold Valid at g
  cases a <;> cases b <;> cases p <;> cases q <;> simp at g
  · exact checked0000
  · exact checked0001
  · exact checked0010
  · exact checked0011
  · exact checked0100
  · exact checked0110
  · exact checked1000
  · exact checked1001
  exact checked1100

theorem hits (g : Valid a b p q) (t : Nat) :
    alarm.fires (history a b p q t) ↔
      (a=false ∧ p=false ∧ t=early b) ∨ (b=false ∧ q=false ∧ t=late a p) :=
  checked a b p q (verified a b p q g) t

theorem exact (t : Nat) :
    alarm.fires (run (board a b) t) ↔
      (a=false ∧ t=early b) ∨ (b=false ∧ t=late a false) := by
  simpa only [ordinary,true_and] using hits a b false false (by simp [Valid]) t

theorem head (g : Valid a b p q) :
    (∃t<1330,alarm.fires (history a b p q t)) ↔ a=false ∧ p=false := by
  constructor
  · rintro ⟨t,l,h⟩
    rcases (hits a b p q g t).mp h with ⟨r,s,_⟩|⟨_,_,e⟩
    · exact ⟨r,s⟩
    unfold late at e
    split at e <;> try split at e
    all_goals omega
  rintro ⟨r,s⟩
  exact ⟨early b,by cases b <;> decide,(hits a b p q g _).mpr (.inl ⟨r,s,rfl⟩)⟩

theorem tail (g : Valid a b p q) :
    (∃t≥1330,alarm.fires (history a b p q t)) ↔ b=false ∧ q=false := by
  constructor
  · rintro ⟨t,l,h⟩
    rcases (hits a b p q g t).mp h with ⟨_,_,e⟩|⟨r,s,_⟩
    · unfold early at e
      split at e <;> omega
    exact ⟨r,s⟩
  rintro ⟨r,s⟩
  exact ⟨late a p,by cases a <;> cases p <;> decide,
    (hits a b p q g _).mpr (.inr ⟨r,s,rfl⟩)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
