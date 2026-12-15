import Rule30.HiddenTileBirchSignal

/-! Restrict the two trains to one active stage. Both finish
before the alternating stripe begins to load the next word. -/
namespace Rule30.HiddenTile.Birch

def first (a : Bool) (t : Nat) := a=true ∧ ∃ k,k≤273 ∧ t=275+14*k
def second (a b : Bool) (t : Nat) := b=true ∧ ∃ k,t=4234+Reed.delay a b+14*k
def hit (a b : Bool) (t : Nat) := t<4711 ∧ (first a t ∨ second a b t)

variable {a b : Bool} {t k : Nat}

theorem early (b : Bool) (l : k≤273) :
    detector.fires (run (Reed.start true b) (275+14*k)) := by
  have e := (stored b).after (9+14*k)
  rw [←run_add,show 266+(9+14*k)=275+14*k by omega,
    show (9+14*k)%14=9 by omega] at e
  exact (congruent (fun i lo _ => light_cone (fun j u _ => before true b j (by omega)))).mpr
    (hot e)

theorem last (a : Bool) (k : Nat) :
    detector.fires (run (Reed.start a true) (4234+Reed.delay a true+14*k)) := by
  have e := (Reed.stored a true).2.2.after (9+14*k)
  rw [←run_add,←run_add,show 4225-0+(Reed.delay a true+(9+14*k))=
    4234+Reed.delay a true+14*k by omega,show (9+14*k)%14=9 by omega] at e
  exact hot e

theorem single (a b : Bool) (t : Nat) :
    detector.fires (run (Reed.start a b) t) ↔ first a t ∨ second a b t := by
  constructor
  · intro g
    rcases (Reed.reports a b t).mp (narrow g) with ⟨rfl,i,l,rfl⟩|h
    · by_cases u : i≤273
      · exact .inl ⟨rfl,i,u,rfl⟩
      rw [show i=274 by omega] at g
      exact (blocked ((ordinary true b 4111 1).trans (by decide +kernel)) g).elim
    exact .inr h
  rintro (⟨rfl,i,l,rfl⟩|⟨e,h⟩)
  · exact early b l
  subst b
  obtain ⟨i,rfl⟩ := h
  exact last a i

theorem firstSample (a b : Bool) : hit a b 709 ↔ a=true := by
  constructor
  · rintro ⟨_,⟨g,_⟩|⟨_,i,v⟩⟩
    · exact g
    omega
  exact fun h => ⟨by decide,.inl ⟨h,31,by decide,rfl⟩⟩

theorem lastSample (a b : Bool) : hit a b 4710 ↔ b=true := by
  constructor
  · rintro ⟨_,⟨_,i,l,v⟩|⟨g,_⟩⟩
    · omega
    exact g
  rintro rfl
  cases a
  · exact ⟨by decide,.inr ⟨rfl,0,rfl⟩⟩
  exact ⟨by decide,.inr ⟨rfl,26,rfl⟩⟩

end Rule30.HiddenTile.Birch
