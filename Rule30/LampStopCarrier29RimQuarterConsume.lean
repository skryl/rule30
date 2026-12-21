import Rule30.LampStopCarrier29RimQuarterAccumulator

/-! Three separate raw writes causally consume the generated high bit.
An intervention at that bit alone reverses each indicated XOR action. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Register
open Quad.Pulse.Beat.Toggle.Meet (force)

/-- The receiver changes exactly when it takes a one. -/
def wrote (x : Row) (n t : Nat) :=
  frame x t (-↑(n+9:Nat)) ^^ frame x (t+1) (-↑(n+9:Nat))

def flip (x : Row) (n : Nat) := force x (n+8) (!(x (-↑(n+8:Nat))))

def Window (i : Fin 3) (t : Nat) :=
  if i.val=0 then t<4 else if i.val=1 then 4≤t ∧ t<7 else 7≤t ∧ t<9

instance (i : Fin 3) (t : Nat) : Decidable (Window i t) := by
  unfold Window
  infer_instance

private def sample (u : Nat) (b e : Bool) (i : Fin 3) : Fin 9 :=
  let shut (t : Nat) := (after u b e (8+t)).testBit 7
  if i.val=0 then if !shut 0 then 0 else if !shut 1 then 1 else if !shut 2 then 2 else 3
  else if i.val=1 then if !shut 4 then 4 else if !shut 5 then 5 else 6
  else if !shut 7 then 7 else 8

theorem clear (u : Nat) (b e : Bool) (i : Fin 3) :
    ∃t : Fin 9, Window i t.val ∧ (after u b e (8+t.val)).testBit 7=false := by
  have h : ∀j : Fin 8,∀b e : Bool,∀i : Fin 3,
      let t := sample j.val b e i
      Window i t.val ∧ (after j.val b e (8+t.val)).testBit 7=false := by
    decide +kernel
  refine ⟨sample (u%8) b e i,?_⟩
  have f := h ⟨u%8,by omega⟩ b e i
  simp only [after,code,Nat.mod_mod] at f
  exact f

variable {x : Row} {n k w t : Nat} {d : Bool}

theorem taking (l : frame x t (-↑(n+7:Nat))=false) :
    wrote x n t=frame x t (-↑(n+8:Nat)) := by
  rw [wrote,Three.drift,show -↑(n+9:Nat)+1= (-↑(n+8:Nat):Int) by omega,
    show -↑(n+9:Nat)+2= (-↑(n+7:Nat):Int) by omega,l]
  cases frame x t (-↑(n+9:Nat)) <;> cases frame x t (-↑(n+8:Nat)) <;> rfl

theorem changed (l : frame x t (-↑(n+7:Nat))=false) :
    wrote (flip x n) n t ≠ wrote x n t := by
  have h : Rightmost (flip x n) x (-↑(n+8:Nat)) := by
    constructor
    · simp [flip,Quad.Pulse.Beat.Toggle.Meet.force]
    intro i g
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  have u := Ruler.front h t
  have v := (u.2 (-↑(n+7:Nat)) (by omega)).trans l
  rw [taking v,taking l]
  exact u.1

def contactRow (x : Row) (d : Bool) (k : Nat) :=
  frame x (departure d k+8)

theorem Active.used (a : Active x n d k w) (i : Fin 3) :
    ∃t : Fin 9,Window i t.val ∧ frame (contactRow x d k) t.val (-↑(n+7:Nat))=false := by
  obtain ⟨t,u,h⟩ := clear (w+lag d k) (odd k) (lowBit d k) i
  refine ⟨t,u,?_⟩
  rw [contactRow,←Ruler.add,Nat.add_assoc]
  exact (a.process (by omega) 7 (by decide)).trans h

theorem Active.causal (a : Active x n d k w) (i : Fin 3) :
    let y := contactRow x d k
    ∃t : Fin 9,Window i t.val ∧
      wrote y n t.val=frame y t.val (-↑(n+8:Nat)) ∧
      wrote (flip y n) n t.val ≠ wrote y n t.val := by
  obtain ⟨t,u,h⟩ := a.used i
  exact ⟨t,u,taking h,changed h⟩

end Adjust.Quarter.Register
end Rule30.LampStop.Carrier29.Rim
