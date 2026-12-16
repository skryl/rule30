import Rule30.DoubleRelayBobbinTrackFlareEchoWave

/-! Include the entire history in a recurring verdict, even in a
diagnostic where one site changes during execution. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false

structure Reports (film : Nat → Row) (date : Nat) : Prop where
  first : alarm (film date)
  earlier : ∀t<date,clear (film t)
  forever : ∀k,∃t,date+26*k≤t ∧ t≤date+39*k ∧ alarm (film t)

structure Verdict (film : Nat → Row) (b : Bool) (date : Nat) : Prop where
  yes : b=true → Reports film date
  no : b=false → ∀t,clear (film t)

variable {x : Row} {n d : Nat} {b : Bool} {f g : Nat → Row}

theorem Reports.recurrent (h : Reports f d) (cut : Nat) : ∃t≥cut,alarm (f t) := by
  obtain ⟨t,l,_,v⟩ := h.forever cut
  exact ⟨t,by omega,v⟩

theorem Verdict.exact (h : Verdict f b d) :
    ((∃t,alarm (f t)) ↔ b=true) ∧ ((∀cut,∃t≥cut,alarm (f t)) ↔ b=true) := by
  have e : ∀t,alarm (f t) → b=true := by
    intro t l
    cases z : b
    · exact False.elim (l (h.no z t))
    rfl
  exact ⟨⟨fun ⟨t,l⟩ => e t l,fun a => ⟨d,(h.yes a).first⟩⟩,
    ⟨fun l => by obtain ⟨t,_,m⟩ := l 0;exact e t m,fun a => (h.yes a).recurrent⟩⟩

theorem Verdict.transfer (h : Verdict f b d) (a : ∀t i,i<2 → f t i=g t i) : Verdict g b d := by
  have e (t : Nat) : word (g t) (-5) 7=word (f t) (-5) 7 :=
    Center.words_equal fun j l => (a _ _ (by omega)).symm
  constructor
  · intro z
    have q := h.yes z
    refine ⟨?_,?_,?_⟩
    · rw [alarm,e];exact q.first
    · intro t l;rw [clear,e];exact q.earlier t l
    intro k
    obtain ⟨t,l,u,v⟩ := q.forever k
    exact ⟨t,l,u,by rw [alarm,e];exact v⟩
  intro z t
  rw [clear,e];exact h.no z t

theorem record (h : Armed x (site n)) (a : first x d) :
    Reports (run x) d := ⟨broken a.1,fun _ l => before h a l,echo h a⟩

theorem silent (h : Armed x (site n)) (a : ¬rings x) (t : Nat) : clear (run x t) := by
  exact Classical.byContradiction fun g => a ((result h).2.1.mp ⟨t,g⟩)

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
