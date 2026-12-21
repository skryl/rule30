import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyLayout

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The output is a high prefix ending with a low. The samples are single bits on
one ordinary Rule 30 trajectory. The stopping position is exactly the weighted
sum of the computed formulas.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

theorem probe {v : List Weight.Op} (hn : 2≤n) (h : Weight.State x n 0 2)
    (c : Carries v 2 0 2 j) (d : drop x n=tape (Weight.layout (v++[.read])) s)
    (l : k≤j) :
    steps x (12*Weight.cost v + (12*k+192)) (n+Weight.width v+265) = decide (k<j) := by
  rw [Weight.layout,List.flatMap_append,←Weight.layout,List.flatMap_cons,tape_append,tape_append] at d
  obtain ⟨g,f⟩ := Weight.run v hn h d c.safe
  rw [c.count,c.next,show j=k+(j-k) by omega] at g
  rw [Weight.waiting] at f
  have z := g.delay
  have q := g.pulses.split.1
  have y : drop (steps (steps x (12*Weight.cost v)) (12*k)) (n+Weight.width v)=
      tape Weight.Op.read.tiles
        (fillTrace (stack k) (fillTrace (stack (Weight.cost v)) (tape [] s))) := by
    rw [Repeat.before,show trace _ _ _=stack k from q,f]
    exact Weight.waiting Weight.Op.read.tiles _ k
  rw [steps_add,steps_add,Weight.probeField (by omega) z y]
  simp only [show 0<j-k ↔ k<j by omega]

def date (u : Program α) (k : Nat) := 202+12*fee (code u)+12*k
def site (u : Program α) (k : Nat) : Int :=
  ↑(date u k)-↑(36+width (code u)+265:Nat)
def sample (a : α → Bool) (u : Program α) (k : Nat) :=
  Rule30.run (board a u) (date u k) (site u k)

theorem report (a : α → Bool) (u : Program α) (l : k≤total a u) :
    sample a u k=decide (k<total a u) := by
  let v := script a (code u)
  obtain ⟨h,d⟩ := Weight.ready (v++[.read])
  have z : Weight.State (steps (Weight.prepare (v++[.read])) 12) 36 0 2 := ⟨rfl,h⟩
  have b := all a u 0
  rw [Nat.zero_add] at b
  have e := probe (by decide) z b d l
  rw [←steps_add,(fixed a (code u)).1,(fixed a (code u)).2,
    show 12+(12*fee (code u)+(12*k+192))=2+date u k by unfold date;omega,
    steps_add,←Weight.warm,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,sample,board,Weight.board,site] using e

theorem first (a : α → Bool) (u : Program α) :
    (∀k<total a u,sample a u k=true) ∧ sample a u (total a u)=false := by
  constructor
  · intro k h
    rw [report a u (by omega),decide_eq_true h]
  rw [report a u (Nat.le_refl _),decide_eq_false (by omega)]

theorem threshold (a : α → Bool) (u : Program α) (n : Nat) :
    n≤total a u ↔ ∀k<n,sample a u k=true := by
  obtain ⟨yes,no⟩ := first a u
  constructor
  · exact fun h k l => yes k (by omega)
  intro h
  by_cases e : total a u<n
  · rw [h _ e] at no
    contradiction
  omega

theorem budget (a : α → Bool) (u : Program α) :
    date u (total a u)≤202+9156*work u ∧ 8948+width (code u)≤8948+12940*work u := by
  have h := estimates u
  have g := bounded a u
  unfold date
  omega

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
