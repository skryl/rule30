import Rule30.CompassQueueFlareGroveResult

/-! The test is local even though decoding an entire Grove
configuration uses global information. The marked phase visits the
same four cells on every trial, including the infinite branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

theorem alignedVisit (h : w.length=2^d) (a : Before d w (stepAt k)) :
    Bell.Crest.Scan.Relay.Before (pack d w) (3*k+1) := by
  intro t l
  rcases matched h with g|⟨i,_,g,p⟩
  · exact (g.2 t).2
  have r := a.within g
  unfold stepAt at r
  exact (p.1 t (by omega)).2

theorem atContact (h : w.length=2^d) (k : Nat) :
    view d w (stepAt k)=Cut.Double.view (pack d w) (3*k+1) := by
  rw [view,installed h,onTime,Cut.Double.view,Cut.Double.schedule]

theorem phase (a : Before d w (stepAt k)) :
    (atStep (input d w) (stepAt k)).phase=target.mark := by
  have l : Focus.Path.live program (input d w) (stepAt k) := fun i h => (a i h).1
  rw [atStep,(Focus.Path.reaches l).1]
  apply Fin.ext
  change 3*stepAt k/3%6=5
  unfold stepAt;omega

theorem nonempty (h : w.length=2^d) (a : Before d w j) :
    (atStep (input d w) j).tape≠[] := by
  rcases a.present h with e|m
  · exact e.1
  intro q
  have t := m.2
  rw [q] at t
  contradiction

theorem literal (h : w.length=2^d) (a : Before d w (stepAt k)) :
    let x := view d w (stepAt k)
    x 7=true ∧ x 8=true ∧ x 9=false ∧
    (atStep (input d w) (stepAt k)).tape.head?=some (!x 10) := by
  have b := Cut.Double.readAt (form _ _) (alignedVisit h a)
  dsimp only at b ⊢
  rw [←atContact h k] at b
  obtain ⟨_,u,v,z,_⟩ := b
  refine ⟨u,v,z,?_⟩
  have e := a.visible h
  rw [Cut.fires,and_iff_right u,and_iff_right v,and_iff_right z] at e
  have p := phase a
  have t := nonempty h a
  rw [Plan.Target.marked,and_iff_right p] at e
  cases r : (atStep (input d w) (stepAt k)).tape with
  | nil => contradiction
  | cons b s =>
    rw [r] at e
    cases f : view d w (stepAt k) 10 <;> cases b <;> simp_all

theorem change (h : w.length=2^d) (a : Before d w (stepAt k)) :
    let y := Copy.flip (view d w (stepAt k)) 10
    (target.marked (atStep (input d w) (stepAt k)) → ¬Cut.panel.eventually y ∧ ¬rings y) ∧
    (¬target.marked (atStep (input d w) (stepAt k)) → Cut.panel.fires y ∧ first y 16) := by
  have p := Cut.Double.readAt (form _ _) (alignedVisit h a)
  rw [←a.visible h,atContact h k,p.2.2.2.2.2]
  exact Cut.Double.edited (form _ _) (alignedVisit h a)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
