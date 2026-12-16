import Rule30.CopperGuardFarContact
import Rule30.CouplerCompactResult
/-! The temporal version is equivalent to the Wicket compactness question.
The test itself is only required on finite patches with one fixed
western phase and one fixed eastern exterior. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

open Coupler.Wicket.Compact (Forever uniform)
variable {f : Test} {x E : Row} {q a : Int} {t : Nat}

theorem forever (E : Row) (q a : Int) :
    (∃f,Observable f ∧ Safe E q f ∧ Complete E q f) ↔ ¬ Forever a := by
  rw [iffDeadline]
  constructor
  · rintro ⟨t,h⟩ ⟨x,p,e⟩
    obtain ⟨k,_,l⟩ := h x a p
    exact e k l.1
  intro g
  have r : ∀x, Ready x a → ∃k,Low x a k := by
    intro x p
    apply Classical.byContradiction
    intro e
    exact g ⟨x,p,fun j y => e ⟨j,y⟩⟩
  obtain ⟨n,_,v⟩ := (uniform a).mp r
  refine ⟨11*2^n,?_⟩
  intro x b l
  obtain ⟨k,f,y⟩ := v _ (shift l a)
  have t (j : Nat) : Low (slide x (b-a)) a j ↔ Low x b j := by
    rw [Low,Low,slideRun,slide,show a+3+(b-a)=b+3 by omega]
  exact ⟨k,by omega,(t k).mp y.1,fun j u p => y.2 j u ((t j).mpr p)⟩

theorem silent (o : Observable f) (s : Safe E q f) (e : Tail E x) (h : Forever a) :
    ¬ f x t := by
  intro l
  obtain ⟨z,r,p⟩ := h
  obtain ⟨j,_,v⟩ := forced o s e l z a r
  exact p j v.1

end Rule30.Copper.GuardFar
