import Rule30.HiddenFollowRotorCellClock

/-!
A self-timed read of D followed by a write of its complement to A.
The A wire previously carried 1 at every corresponding idle contact.
The first marker at a fixed station reports D. Both assignments of D
occur on untouched runs. The later one-cell interventions are diagnostics.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Cell
open HiddenTile
open Ruler (frame)
open Gate (start station atGate rail date)
open Pair (Bits Initial)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)

variable {x : Row} {f g : Bits} {k t : Nat} {d : Bool}

theorem Active.begin (h : Active x d k) :
    Dark x (sample k) ∧ Source (run x (sample k)) k d := by
  obtain ⟨v,w⟩ := h.arrive
  obtain ⟨r,s⟩ := reach w
  rw [←run_add] at s
  refine ⟨?_,s⟩
  intro i l b
  by_cases a : i<start k
  · exact v i a b
  have p := r (i-start k) (by unfold sample at l;omega) b
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at p

theorem forward (h : Source x k d) (u : Bool) :
    let y := change x k u
    let z := run y 109
    z (rail k+1539)=(!u) ∧ Path.Report y station (date k-sample k) u ∧
    ∀a,Path.Report (send z k a) station (date k-atGate k) (!a) := by
  obtain ⟨v,w⟩ := update h u
  have p := raw w
  have r := output w (!u)
  rw [Bool.not_not,send,untouched p] at r
  refine ⟨p,?_,output w⟩
  have e := before v r
  rwa [show 109+(date k-atGate k)=date k-sample k by unfold date atGate sample start;omega] at e

/-- This is the ordinary orbit, with the matched index supplied to the theorem
only to state its postconditions. Machine initialization takes f, g and d. -/
theorem Active.response (h : Active x d k) :
    (∀n,33+34*n≤start k → frame x (33+34*n) 472=d ∧ frame x (6+34*n) 345=true) ∧
    frame x (sample k) 472=d ∧ frame x (atGate k) 345=(!d) ∧
    Path.Report x station (date k) d := by
  obtain ⟨v,w⟩ := h.begin
  have p := read w
  have r := forward w d
  dsimp only at r
  rw [change,untouched p,←run_add,show sample k+109=atGate k by unfold sample atGate;omega] at r
  have z := before v r.2.1
  rw [Nat.add_sub_of_le (by unfold sample start date;omega)] at z
  rw [show port k+1666=472+↑(sample k) by unfold port;omega] at p
  rw [show rail k+1539=345+↑(atGate k) by unfold rail;omega] at r
  exact ⟨h.1.hold,p,r.1,z⟩

theorem respond (d : Bool) (h : Initial f g k) :
    let x := machine f g d
    frame x (sample k) 472=d ∧ frame x (atGate k) 345=(!d) ∧
    Path.Report x station (date k) d :=
  (active d h).response.2

/-- Changing only the live data ray controls both the later A and
the detector. Independently assigning A overrides the report. -/
theorem test (d u : Bool) (h : Initial f g k) :
    let x := machine f g d
    let y := change (run x (sample k)) k u
    let z := run y 109
    Dark x (sample k) ∧ Dark y 109 ∧
    z (rail k+1539)=(!u) ∧ Path.Report y station (date k-sample k) u ∧
    ∀a,Path.Report (send z k a) station (date k-atGate k) (!a) := by
  obtain ⟨v,w⟩ := (active d h).begin
  exact ⟨v,(update w u).1,forward w u⟩

theorem no_match (d : Bool) (h : ∀i,(f i && g i)=false) (n : Nat) :
    let x := machine f g d
    frame x (33+34*n) 472=d ∧ frame x (6+34*n) 345=true ∧
    ∀b,¬Mark (run x n) station b := by
  have z := (held d (Gate.absent h _)).hold n (Nat.le_refl _)
  exact ⟨z.1,z.2,(held d (Gate.absent h _)).silent⟩

theorem alarm (f g : Bits) (d : Bool) :
    (∃t b, Mark (run (machine f g d) t) station b) ↔ ∃i,(f i && g i)=true := by
  constructor
  · rintro ⟨t,b,u⟩
    by_cases h : ∃i,(f i && g i)=true
    · exact h
    exact False.elim ((no_match d (fun i => Bool.eq_false_iff.mpr (fun e => h ⟨i,e⟩)) t).2.2 b u)
  rintro ⟨i,l⟩
  obtain ⟨r,a⟩ := Pair.least l
  exact ⟨date r,d,((respond d a).2.2.2.1 _).mpr rfl⟩

end Rule30.HiddenFollow.Phase.Rotor.Cell
