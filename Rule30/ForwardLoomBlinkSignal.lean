import Rule30.ForwardLoomBlinkRate

/-! Exact release and detector history for each input age.
These equalities also hold at dates that have no nonempty parse. -/
namespace Rule30.SparseTag.Ratio.Blink
open ForwardLoom.Blink (site touch alter clocked falling)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (n : Nat) (e : Nat)

def contact := run (clock n e).x (ticks n)
def next := run (clock n e).x (ticks n+1)
def head := site (ticks n)
def pin := (ForwardLoom.Blink.stage (ticks n)).point
def report := clocked (ticks n)

theorem geometry : head n=75362+49464*↑(ticks n) ∧ report n=247002+164530*ticks n :=
  ForwardLoom.Blink.layout _

theorem adjacent : pin n=head n-1 := by rw [pin,head,site];omega

theorem location : (clock n e).tap (address n+1)+↑(ticks n)=head n :=
  (mount n).point (selected n) e

theorem first : (clock n e).x=ForwardLoom.Blink.start (ticks n) (source n e) :=
  (mount n).unwrapped (selected n) e

theorem held : contact n e=touch (ticks n) (source n e) := by rw [contact,first];rfl

theorem sent : next n e=ForwardLoom.Blink.release (ticks n) (source n e) := by rw [next,first];rfl

theorem actual : contact n e (head n)=value n e := by
  have z : (mount n).t=(mount n).ref.P*(rate n*age n) := by
    change ticks n=(panel n).P*_
    rw [dyadic,ticks,Nat.mul_assoc]
  have g := (mount n).contact (rate n*e) z
  rw [←Nat.mul_add] at g
  rw [contact,clock,ForwardLoom.Blink.Mount.wrapper]
  exact g

theorem signed :
    contact n e (head n-2)=true ∧ contact n e (head n-1)=false ∧
    next n e (pin n)=(!value n e) ∧ (falling (contact n e) (head n) ↔ value n e=true) := by
  obtain ⟨a,b,_⟩ := ForwardLoom.Blink.pinned (ticks n) (source n e)
  have h : next n e (pin n)=(!value n e) := by
    rw [←actual,held,sent]
    exact ForwardLoom.Blink.delivered (ticks n) (source n e)
  refine ⟨by rw [held];exact a,by rw [held];exact b,h,?_⟩
  rw [falling,←adjacent]
  change contact n e (head n-2)=true ∧ next n e (pin n)=false ↔ _
  rw [h]
  rw [held]
  rw [Bool.not_eq_false'];exact and_iff_right a

theorem exact (u : Nat) :
    detector.fires (run (clock n e).x u) ↔ u=report n ∧ value n e=true := by
  rw [←actual,first,held]
  exact ForwardLoom.Blink.time (ticks n) (source n e) u

theorem result : detector.eventually (clock n e).x ↔ value n e=true := by
  constructor
  · rintro ⟨u,h⟩;exact ((exact n e u).mp h).2
  intro h
  exact ⟨_,(exact n e _).mpr ⟨rfl,h⟩⟩

def edit := alter (contact n e) (head n)
def veto := alter (next n e) (pin n)
def rescue := alter (step (edit n e)) (pin n)

theorem reversed :
    (detector.eventually (edit n e) ↔ value n e=false) ∧
    (detector.eventually (veto n e) ↔ value n e=false) ∧
    (detector.eventually (rescue n e) ↔ value n e=true) := by
  rw [←actual,veto,rescue,edit,held,sent]
  exact ForwardLoom.Blink.interventions (ticks n) (source n e)

end Rule30.SparseTag.Ratio.Blink
