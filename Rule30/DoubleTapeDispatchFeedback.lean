import Rule30.DoubleTapeDispatchCarry

/-! One late carry change reverses every subsequent selected register
and every later selected carry, with no further intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def Feedback (y : Row) (j : Int) (q : Bool) :=
  let z := toggle y j q
  (∀ i≠address j q, z i=frame y 28 i) ∧
  ∀ t, let a := edge j t
       let b := edge (j-64) t
       raw (frame z (8*t)) a q≠wire (frame y (8*t)) a q ∧
       active (frame z (4+8*t)) b q≠active (frame y (32+8*t)) b q

variable {x y : Row} {j : Int} {q p : Bool} {k : Nat}

theorem Live.phases (h : Live y j q p) (t : Nat) :
    let z := toggle y j q
    raw (frame z (8*t)) (edge j t) q=(!cycle p t) ∧
    active (frame z (4+8*t)) (edge (j-64) t) q=(!cycle p t) := by
  obtain ⟨a,f,b⟩ := h.afterEdit
  dsimp only
  cases t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Ruler.origin,show edge j 0=j by unfold edge;omega,
      show edge (j-64) 0=j-64 by unfold edge;omega,(toggle.changes _ _ _).1,
      h.outgoing,cycle]
    exact ⟨rfl,a⟩
  | succ t =>
    have c := retain f (by have := pivot.bounds q;omega) b t
    rw [cycle,Bool.not_not]
    constructor
    · rw [show 8*(t+1)=5+8*t+3 by omega,Ruler.add,Ruler.add,raw,address,
        show edge j (t+1)+pivot q-70=edge (j-80) t+pivot q-6 by unfold edge;omega]
      exact rawThree c
    rw [show 4+8*(t+1)=5+8*t+7 by omega,Ruler.add,Ruler.add,
      show edge (j-64) (t+1)=edge (j-80) t by unfold edge;omega]
    exact selected c

theorem Live.feedback (h : Live y j q p) : Feedback y j q := by
  refine ⟨(toggle.changes _ _ _).2,?_⟩
  intro t
  have a := h.run 4
  rw [show edge j 4=j-64 by unfold edge;omega,show cycle p 4=p by cases p <;> decide] at a
  have e := (a.run t).dual.selected
  rw [←Ruler.add] at e
  obtain ⟨r,s⟩ := h.phases t
  dsimp only
  rw [r,s,(h.run t).outgoing,e]
  simp

def Running (x : Row) (j : Int) (q : Bool) :=
  ∀ k≥608, ∃ p,
    let y := opening x k
    let a := edge j k
    Live y a q p ∧ Feedback y a q ∧
    (∀ t, active (frame (edit y a q) (8*t)) (edge a t) q=(!cycle p t)) ∧
    ∀ u v, Live (frame (set y a u v) 64) (a-128) q (state q p u v)

theorem recurrent (h : Tail x j) : Running x j (x j) := by
  intro k lo
  obtain ⟨p,f⟩ := ready h k lo
  exact ⟨p,f.live,f.live.feedback,f.reverse,f.live.return⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
