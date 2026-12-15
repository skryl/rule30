import Rule30.CompassBellCrestPotentialExample

/-!
Exact installation and alarm times for the unequal program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Turn
open Pulse (Word)
open Plan (Target)
open Aligned (First)
private theorem atStart {p : Target} (a : Deck p) {w : Word} {d : Nat}
    (h : First p (p.start w) d) (u : (a.data w d).length=1) :
    Early.First (a.code.row w) 9 (11+286*Padded.offset p w d) ∧
    Queue.Flare.first (a.code.row w) (40+286*Padded.offset p w d) := by
  have b := (a.current w d h.1).mpr h.2
  obtain ⟨j,l,e⟩ := List.mem_iff_getElem.mp b
  have c : (a.data w d)[0]?=some true := by
    rw [show 0=j by omega,List.getElem?_eq_getElem l,e]
  obtain ⟨v,r⟩ := a.lead w (show d+1≤a.height from a.early w d h)
  have z : (a.requests w)[Padded.offset p w d]?=some true := by
    rw [Deck.requests,r,←a.counted,List.getElem?_append_left (by
      rw [a.counted,a.counted];exact Padded.ordered p w (by omega))]
    rw [Deck.lines,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,Deck.line,
       List.getElem?_append_left (by omega)]
    exact c
  obtain ⟨i,f,_⟩ := a.bound h
  have y := ((Aligned.discrepancy (a.requests w) w i).mp f).le z
  have q := a.live h.1 i f
  rw [show Padded.offset p w d=i by omega]
  exact Scope.fired f

theorem marked : First target (target.start active) 2 := by
  refine ⟨?_,?_⟩
  · intro i l
    have g : i=0 ∨ i=1 := by omega
    rcases g with rfl|rfl <;> unfold Target.reports <;> decide
  unfold Target.reports;decide

theorem generated :
    Early.First (law.deck.code.row active) 9 2871 ∧
    Queue.Flare.first (law.deck.code.row active) 2900 := by
  have a : (law.deck.data active 2).length=1 :=
    (law.count active 2).trans (by decide)
  have g := atStart law.deck marked a
  rw [show Padded.offset target active 2=10 by decide] at g
  exact g

set_option maxHeartbeats 3000000 in
theorem size : law.height=4 := by decide +kernel

private theorem budget (a : Law target) (h : a.height=4) (w : Pulse.Word) (l : w.length=2) :
    (a.deck.code.data w).length=148786 := by
  rw [(a.deck.budget w).2.2.2,Padded.offset,l,show a.deck.height=4 from h]
  decide

theorem patch :
    (law.deck.code.data active).length=148786 ∧
    (law.deck.code.data quiet).length=148786 :=
  ⟨budget law size active rfl,budget law size quiet rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Turn
