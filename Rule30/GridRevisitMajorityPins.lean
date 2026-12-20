import Rule30.GridRevisitMajorityCore
import Rule30.SelectorWeightedMeasurePins

/-!
The timing patch is constant for each length and threshold. Loading assigns exactly one ordinary cell per input bit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Selector.Weighted

def pin (n j : Nat) : Int := 832+9476*(↑n-↑j)

theorem positions (n i j : Nat) : pin n i=pin n j ↔ i=j := by
  unfold pin
  omega

theorem raw (v : List Bool) (k : Nat) {j : Nat} (h : j<v.length) :
    encode v k (pin v.length j)=v[j] := by
  rw [encode,close,if_neg (by unfold pin;omega),station,HiddenTile.Fir.view,
    show -785+pin v.length j=Measure.pin v.length j by unfold pin Measure.pin;omega]
  exact Measure.raw _ h

theorem common {v u : List Bool} (l : v.length=u.length) (k : Nat) (p : Int)
    (s : ∀j<v.length,p≠pin v.length j) :
    encode v k p=encode u k p := by
  rw [encode,encode,←l,close,close]
  split
  · rfl
  unfold station HiddenTile.Fir.view
  apply Measure.fixed l
  intro j h
  have g := s _ h
  unfold pin at g
  unfold Measure.pin
  omega

theorem single {v u : List Bool} (l : v.length=u.length) (k : Nat) {j : Nat} (h : j<v.length)
    (a : ∀r, ∀g : r<v.length,r≠j → v[r]=u[r]'(by omega)) (p : Int) :
    encode u k p=if p=pin v.length j then u[j]'(by omega) else encode v k p := by
  by_cases w : ∃r<v.length,p=pin v.length r
  · obtain ⟨r,g,rfl⟩ := w
    simp only [positions,raw v k g]
    have f : encode u k (pin v.length r)=u[r]'(by omega) := by
      rw [l,raw _ _ (by omega)]
    rw [f]
    split
    · subst r;rfl
    exact (a r g (by assumption)).symm
  rw [if_neg (fun e => w ⟨j,h,e⟩)]
  exact (common l k p (fun r g e=>w ⟨r,g,e⟩)).symm

theorem observed (v : List Bool) (k : Nat) :
    (∃t,t+12≤cutoff v.length k ∧ fires (encode v k) t) ↔ k≤v.count true := by
  constructor
  · rintro ⟨t,_,b⟩
    exact (threshold _ _).mp ⟨t,b⟩
  intro h
  exact ⟨_,(signal h).2,(signal h).1⟩

end Rule30.Grid.Revisit.Majority
