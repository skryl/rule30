import Rule30.CompassBellCrestPaddedLayout

/-!
The first physical report lies strictly inside the first reporting
frame's interval. Every earlier ordinary tick is quiet, even when
the source continues silently forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
open Pulse (Word)
open Plan (Target)
open Aligned (Fits Before First High frame)
open Ribbon (layout Fault trigger)
open Queue.Flare (first)

variable {p : Target} {w : Word} {d i : Nat}

theorem live (a : Fits p) (h : Before p (p.start w) d) :
    Scope.Live (address p w) (offset p w d) := by
  intro i f
  have g := (Aligned.discrepancy (requests p w) w i).mp f
  have e : d≤p.prog.size := by
    by_cases u : d≤p.prog.size
    · exact u
    exact False.elim ((before p a w _).mpr (fun j l => h j (by omega)) g.member)
  obtain ⟨v,r⟩ := lead p w e
  rw [←counted]
  by_cases u : i<(lines p w d).length
  · have b := g.1
    rw [requests,r,List.getElem?_append_left u] at b
    exact False.elim ((before p a w _).mpr h (List.mem_iff_getElem.mpr
      ⟨i,u,Option.some.inj ((List.getElem?_eq_getElem u).symm.trans b)⟩))
  omega

theorem bound (a : Fits p) (h : First p (p.start w) d) :
    ∃ i, Fault (layout (address p w)) i ∧ i<offset p w (d+1) := by
  have u : true∈lines p w (d+1) := by
    apply Classical.byContradiction
    exact fun e => (before p a w _).mp e d (by omega) h.2
  obtain ⟨i,g⟩ := Aligned.earliest u
  have q := Aligned.early p a _ h
  obtain ⟨v,e⟩ := lead p w (show d+1≤p.prog.size by omega)
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g.1
  refine ⟨i,?_,by rw [←counted];exact l⟩
  rw [address,Aligned.discrepancy,requests,e]
  refine ⟨by rw [List.getElem?_append_left l];exact g.1,?_⟩
  intro j f
  rw [List.getElem?_append_left (by omega)]
  exact g.2 j f

theorem interval (a : Fits p) (h : First p (p.start w) d) :
    ∃ i, offset p w d≤i ∧ i<offset p w (d+1) ∧
      Early.First ((code p).row w) 9 (11+286*i) ∧
      first ((code p).row w) (40+286*i) := by
  obtain ⟨i,f,l⟩ := bound a h
  exact ⟨i,live a h.1 i f,l,Scope.fired f⟩

theorem clear (a : Fits p) (h : Before p (p.start w) d) {t : Nat}
    (l : t<286*offset p w d) :
    ¬trigger.fires (run ((code p).row w) t) ∧
    ¬Relay.alarm.fires (run ((code p).row w) t) := by
  rw [encoded,Relay.literal]
  rcases Ribbon.all (address p w) with ⟨_,c⟩|⟨i,_,f⟩
  · exact ⟨fun g => (Scope.quiet c).1 ⟨_,g⟩,fun g => (Scope.quiet c).2 ⟨_,g⟩⟩
  have u := live a h i f
  exact ⟨(Scope.fired f).1.2 _ (by omega),(Scope.fired f).2.2 _ (by omega)⟩

def scene (p : Target) (w : Word) (d : Nat) :=
  Scope.scene (address p w) (offset p w d)

theorem now (a : Fits p) (h : First p (p.start w) d) :
    ∃ j, j+29<ticks p (frame p (p.start w) d) ∧
      trigger.fires (run (scene p w d) j) ∧
      Relay.alarm.fires (run (scene p w d) (j+29)) := by
  obtain ⟨i,l,u,b,c⟩ := interval a h
  have := period p w d
  refine ⟨11+286*i-286*offset p w d,by omega,?_⟩
  rw [scene,Scope.scene,←run_add,←run_add,Nat.add_sub_of_le (by omega),
    show 286*offset p w d+(11+286*i-286*offset p w d+29)=40+286*i by omega,Relay.literal]
  exact ⟨b.1,c.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
