import Rule30.CompassBellCrestAlignedSimulation

/-!
Every unmarked rule appends a whole number of phase cycles.
The table may have any positive size and the marked rule may
have arbitrary length. The same two fixed words work on every
input. The program graph can be prepared before reading the bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Plan (Target)
open Pulse (Word)
open Queue.Flare (first)
open Ribbon (trigger setHead)

theorem certificate :
    ∃ det : Detector, ∀ p : Target, Fits p →
      ∃ e : Encoding, ∃ s : Simulation p.advance p.reports det,
      (∀ w, s.Rel (p.start w) (e.row w)) ∧
      (∀ {a b x}, s.Rel a x → s.Rel b x → a=b) ∧
      (∀ w, det.eventually (e.row w) ↔
        Halts CTS.next p.marked (CTS.initial p.prog w)) :=
  ⟨trigger,fun p a => ⟨code p,sim a,initial a,fun u v => functional u v,localized a⟩⟩

theorem active {u w : Word} {i : Nat} (e : ∀ j<i, u[j]?≠some true) :
    Relay.Before (image u w) (3*i+1) := by
  rcases Ribbon.all (image u w) with ⟨s,_⟩|⟨k,m,g⟩
  · exact fun j _ => s j
  have h := (discrepancy _ _ _).mp g
  have q : i≤k := by
    by_cases z : k<i
    · exact False.elim (e k z h.1)
    omega
  exact fun j l => (m.1 _ (by omega)).2

theorem direct {u w : Word} {i : Nat} (e : ∀ j<i,u[j]?≠some true) :
    let x := run (Ribbon.code.row (image u w)) (11+286*i)
    x 17=u[i]?.getD false ∧
    trigger.fires (setHead x true) ∧ first (setHead x true) 29 ∧
    (∀ t<11, ¬trigger.fires (run (setHead x false) t)) ∧
    (∀ t<40, ¬Queue.Flare.lit (run (setHead x false) t)) := by
  have h := active (w:=w) e
  have g := Ribbon.wire17 h
  dsimp only [Ribbon.snapshot] at g
  rw [show Ribbon.clock (3*i+1)=11+286*i by unfold Ribbon.clock;omega] at g
  refine ⟨?_,g.2⟩
  have t := Growth.phaseHead 0 (image u w) i
  rw [g.1,Bool.eq_iff_iff]
  change ((Growth.state 0 (image u w) (3*i+1)).tape.head?.getD false=true ↔ _)
  rw [←t]
  have m : u[i]?.getD false=true ↔ u[i]?=some true := by
    cases u[i]? <;> simp
  rw [m]
  rcases Ribbon.all (image u w) with ⟨s,b⟩|⟨k,p,q⟩
  · exact iff_of_false (s _) (fun f => (assigned u w i).mpr f (b i))
  have r := (discrepancy _ _ _).mp q
  by_cases z : k=i
  · subst k;exact iff_of_true p.2 r.1
  have l := Relay.earlier h p
  exact iff_of_false (p.1 _ (by omega)).2 (r.2 _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
