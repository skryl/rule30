import Rule30.CompassBellCrestDeck

/-!
The first physical report lies strictly inside the first reporting
frame's interval. Every earlier ordinary tick is quiet, even when
the source continues silently forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Deck
open Pulse (Word)
open Plan (Target)
open Aligned (Before First frame)
open Padded (ticks offset period)
open Ribbon (layout Fault trigger)
open Queue.Flare (first)

variable {p : Target} {w : Word} {d i : Nat}

theorem live (a : Deck p) (h : Before p (p.start w) d) :
    Scope.Live (a.address w) (offset p w d) := by
  intro i f
  have g := (Aligned.discrepancy (a.requests w) w i).mp f
  have e : d≤a.height := by
    by_cases u : d≤a.height
    · exact u
    exact False.elim ((a.before w _).mpr (fun j l => h j (by omega)) g.member)
  obtain ⟨v,r⟩ := a.lead w e
  rw [←a.counted]
  by_cases u : i<(a.lines w d).length
  · have b := g.1
    rw [requests,r,List.getElem?_append_left u] at b
    exact False.elim ((a.before w _).mpr h (List.mem_iff_getElem.mpr
      ⟨i,u,Option.some.inj ((List.getElem?_eq_getElem u).symm.trans b)⟩))
  omega

theorem bound (a : Deck p) (h : First p (p.start w) d) :
    ∃ i, Fault (layout (a.address w)) i ∧ i<offset p w (d+1) := by
  have u : true∈a.lines w (d+1) := by
    apply Classical.byContradiction
    exact fun e => (a.before w _).mp e d (by omega) h.2
  obtain ⟨i,g⟩ := Aligned.earliest u
  have q := a.early _ _ h
  obtain ⟨v,e⟩ := a.lead w (show d+1≤a.height by omega)
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g.1
  refine ⟨i,?_,by rw [←a.counted];exact l⟩
  rw [address,Aligned.discrepancy,requests,e]
  refine ⟨by rw [List.getElem?_append_left l];exact g.1,?_⟩
  intro j f
  rw [List.getElem?_append_left (by omega)]
  exact g.2 j f

theorem interval (a : Deck p) (h : First p (p.start w) d) :
    ∃ i, offset p w d≤i ∧ i<offset p w (d+1) ∧
      Early.First (a.code.row w) 9 (11+286*i) ∧
      first (a.code.row w) (40+286*i) := by
  obtain ⟨i,f,l⟩ := bound a h
  exact ⟨i,live a h.1 i f,l,Scope.fired f⟩

theorem clear (a : Deck p) (h : Before p (p.start w) d) {t : Nat}
    (l : t<286*offset p w d) :
    ¬trigger.fires (run (a.code.row w) t) ∧
    ¬Relay.alarm.fires (run (a.code.row w) t) := by
  rw [encoded,Relay.literal]
  rcases Ribbon.all (a.address w) with ⟨_,c⟩|⟨i,_,f⟩
  · exact ⟨fun g => (Scope.quiet c).1 ⟨_,g⟩,fun g => (Scope.quiet c).2 ⟨_,g⟩⟩
  have u := live a h i f
  exact ⟨(Scope.fired f).1.2 _ (by omega),(Scope.fired f).2.2 _ (by omega)⟩

def scene (a : Deck p) (w : Word) (d : Nat) :=
  Scope.scene (a.address w) (offset p w d)

theorem now (a : Deck p) (h : First p (p.start w) d) :
    ∃ j, j+29<ticks p (frame p (p.start w) d) ∧
      trigger.fires (run (scene a w d) j) ∧
      Relay.alarm.fires (run (scene a w d) (j+29)) := by
  obtain ⟨i,l,u,b,c⟩ := interval a h
  have := period p w d
  refine ⟨11+286*i-286*offset p w d,by omega,?_⟩
  rw [scene,Scope.scene,←run_add,←run_add,Nat.add_sub_of_le (by omega),
    show 286*offset p w d+(11+286*i-286*offset p w d+29)=40+286*i by omega,Relay.literal]
  exact ⟨b.1,c.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Deck
