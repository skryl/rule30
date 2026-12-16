import Rule30.CyclicScanEightLive
import Rule30.CyclicScanEightEdit

/-! At every sufficiently late generation of the same trajectory a one-cell source erasure reverses a later generated target bit. The two Rule 30 reads concern the unedited orbit. The counterfactual removes only a single high from an already generated binary queue. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

namespace Grow


abbrev Configuration := CTS.Config (program machine)
variable {c : Configuration} {b p : Bool} {u v : Tape} {z : Cell}

def atBlock (b : Bool) (u : Tape) := 24*u.length+12*count u+probe b

theorem recorded (h : Holds machine c b (p,u++z::v)) :
    (pass c).tape[atBlock (!b) u]?=some (active z) := by
  rw [h.advance.1]
  exact within _ _ _ _

def lead (p : Bool) (u : Tape) := (walk table p u).2
def pin (p : Bool) (u : Tape) := (walk table p u).1

theorem received (h : Holds machine c b (p,u++target::v)) :
    (pass (pass c)).tape[atBlock b (lead p u)]?=some (pin p u) := by
  have f := h.advance.2
  have g : ∃w,(step table (p,u++target::v)).2=lead p u++mask (pin p u) target::w := by
    change ∃w,(walk table p (u++target::v)).2=_
    rw [walk.append]
    dsimp only
    rw [opening,expose,List.cons_append]
    exact ⟨_,rfl⟩
  obtain ⟨w,e⟩ := g
  let q := (step table (p,u++target::v)).1
  have h' : Holds machine (pass c) (!b) (q,lead p u++mask (pin p u) target::w) := by
    rw [←e]
    exact f
  have a := recorded h'
  have law (x : Bool) : active (mask x target)=x := by cases x <;> rfl
  rw [law,Bool.not_not] at a
  exact a

theorem switched (h : Holds machine c b (p,u++fire::target::v)) :
    ∃d : Configuration,One c d ∧
      (pass (pass c)).tape[atBlock b (lead p (u++[fire]))]?=some (!(pin p u)) ∧
      (pass (pass d)).tape[atBlock b (lead p u)]?=some (pin p u) := by
  obtain ⟨d,e,k⟩ := h.erase
  refine ⟨d,e,?_,received k⟩
  have w : Holds machine c b (p,(u++[fire])++target::v) := by
    rw [List.append_assoc]; exact h
  have a := received w
  have l : pin p (u++[fire])=(!(pin p u)) := by
    rw [pin,walk.append,pin]
    dsimp only
    cases (walk table p u).1 <;> rfl
  rw [l] at a
  exact a

def reached (b : Bool) (s : State) (n : Nat) :=
  iterateSource CTS.next (start machine b s) (date machine b s n)

theorem intervention (b : Bool) (s : State) (h : s.2≠[]) (n : Nat) :
    let k := n+3
    let d := side b k
    let p := (orbit s k).1
    let c := reached b s k
    ∃u v,(orbit s k).2=u++fire::target::v ∧
      Motion.Reads machine b s (index b s k u) true ∧
      Motion.Reads machine b s (index b s (k+1) (descendants s k u fire)) (!(pin p u)) ∧
      ∃e : Configuration,One c e ∧
        (pass (pass c)).tape[atBlock d (lead p (u++[fire]))]?=some (!(pin p u)) ∧
        (pass (pass e)).tape[atBlock d (lead p u)]?=some (pin p u) := by
  dsimp only
  obtain ⟨u,v,f,r,t⟩ := repeated b s h n
  refine ⟨u,v,f,r,t,?_⟩
  have a := Coupled.exact machine b s (n+3)
  rw [matchOrbit] at a
  have e : Holds machine (reached b s (n+3)) (side b (n+3))
      ((orbit s (n+3)).1,u++fire::target::v) := by
    rw [←f]
    exact a
  exact switched e

end Grow

end Rule30.CyclicScan.Coupled
