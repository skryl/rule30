import Rule30.ForwardEdgeSetup

/-!
On every nonhalting execution there is a compatible run of any
number of commands. The selected marker ray lies strictly below
rank 3n after n commands. This descent is relative to the moving
frame, independent of either edge of the finite support.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data panel code launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program Config initial next halted)
open ForwardSlice (Device device)
open ForwardTandem (loaded)
open ForwardBounce (Desk)
open ForwardLocal (Fast serial table)

inductive Trail (d : Nat) (D : Device) : Control → Nat → Control → Prop
  | zero {x} : Trail d D x 0 x
  | more {x y z j} : Command d D x y → Trail d D y j z → Trail d D x (j+1) z

variable {p : Program} {O d n j : Nat} {D : Device} {x y z : Control}
  {Ready : Desk → Prop} {c : Config p}

theorem Trail.unique (f : Fast O d Ready) (h : Trail d D x j y)
    (g : Trail d D x j z) : y=z := by
  induction h generalizing z with
  | zero => cases g;rfl
  | more h _ ih =>
    cases g with
    | more g k => obtain rfl := h.unique f g;exact ih k

theorem Active.trail (h : Active O Ready n x c) (f : Fast O (data p).length Ready)
    (g : Trail (data p).length (device p) x j y) :
    Active O Ready (n+j) y (iterateSource next c j) := by
  induction g generalizing n c with
  | zero => exact h
  | @more a b z j q _ ih =>
    rw [show n+(j+1)=n+1+j by omega]
    exact ih (h.advance f q)

theorem Active.live (h : Active O Ready n x c) (f : Fast O (data p).length Ready)
    (g : ¬Halts next halted c) (j : Nat) :
    ∃ y, Trail (data p).length (device p) x j y := by
  induction j generalizing n x c with
  | zero => exact ⟨_,.zero⟩
  | succ j ih =>
    obtain ⟨a,e,k⟩ := h.step f (fun l => g ⟨0,l⟩)
    have u : ¬Halts next halted (next c) := by
      rintro ⟨t,l⟩
      exact g ⟨t+1,l⟩
    obtain ⟨y,r⟩ := ih k u
    exact ⟨_,.more e r⟩

theorem unbounded (p : Program) (w : Word) (g : ¬Halts next halted (initial p w)) :
    let d := (data p).length
    let x := (code p).row w
    ∃ a, Setup d x a ∧ ∀ j : Nat, ∃ b, Trail d (serial p.size d x) a j b ∧
      ray b.marker.port=(panel p).tap (3*(j+(iterateSource next (initial p w) j).tape.length)+1) ∧
      ray b.marker.port<(panel p).tap (3*j) := by
  obtain ⟨a,e,h⟩ := setup p w
  have f : Fast (launch 0 w) (data p).length (on p w) := (ForwardLocal.equipped p w).1
  refine ⟨a,e,?_⟩
  intro j
  obtain ⟨b,r⟩ := h.live f g j
  have k := (h.trail f r).marker.1
  rw [Nat.zero_add] at k
  refine ⟨b,?_,k,?_⟩
  · rw [table,loaded];exact r
  rw [k]
  exact (panel p).decreasing (by omega)

end Rule30.ForwardEdge
