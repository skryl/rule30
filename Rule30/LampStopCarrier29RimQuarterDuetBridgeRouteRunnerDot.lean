import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerWitness

/-! A nonlinear update with the old magnitude intact.
An arbitrary earlier population count and a sum of pairwise products
jointly select and execute a two-bit command. A second encoding feeds
the product sum directly into an autonomous guard and the final dock. -/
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
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

namespace Product
open Tile.Memory (Table)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)

abbrev Pairs := List (Bool × Bool)

def dot : Pairs → Nat
  | [] => 0
  | (p,q)::v => (p&&q).toNat+dot v

def data : Pairs → List Bool
  | [] => []
  | (p,q)::v => p::true::q::false::data v

def key (w : List Bool) (v : Pairs) := 2*w.count true+dot v

def memory (v : Pairs) (z : Table) := List.replicate v.length (false,false)++z

def row (z : Table) (w : List Bool) (v : Pairs) :=
  board (memory v z) w (data v) false false

theorem size (v : Pairs) : (data v).length=4*v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rcases a with ⟨p,q⟩;simp only [data,List.length_cons,ih];omega

theorem bound (v : Pairs) : dot v≤v.length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    rcases a with ⟨p,q⟩
    rw [dot,List.length_cons]
    cases p && q <;> simp <;> omega

theorem pass (v : Pairs) :
    eval (Feedback.steps (data v)) false=false ∧
    cost (Feedback.steps (data v)) false=v.length+dot v := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons a v ih =>
    rcases a with ⟨p,q⟩
    have c (p q : Bool) :
        cost (Feedback.steps (data ((p,q)::v))) false=
        1+(p&&q).toNat+cost (Feedback.steps (data v)) false := by
      cases p <;> cases q <;>
        simp only [data,Feedback.steps,cost,Op.output,Op.add,Logic.output,Bool.not_true,
          Bool.not_false,Bool.true_and,Bool.false_and,Bool.toNat_true,Bool.toNat_false,
          Nat.zero_add] <;> omega
    have e : eval (Feedback.steps (data ((p,q)::v))) false=eval (Feedback.steps (data v)) false :=
      by cases p <;> cases q <;> rfl
    rw [e,c,ih.2,dot,List.length_cons]
    exact ⟨ih.1,by omega⟩

theorem price (w : List Bool) (v : Pairs) :
    arm w (data v) false false=v.length+key w v := by
  have h := (Feedback.score (data v) false).2.symm.trans (pass v).2
  have y : last (data v) false false=false := by simp [last,Logic.output]
  rw [arm,h,y,key];simp;omega

theorem enough (w : List Bool) (v : Pairs) (z : Table)
    (l : 2*w.length+v.length<z.length) : key w v<z.length := by
  have a : w.count true≤w.length := List.count_le_length
  have := bound v
  unfold key;omega

theorem execute (w : List Bool) (v : Pairs) (z : Table) (h : key w v<z.length) :
    let x := row z w v
    let d := z[key w v]
    let t := 55245+Tile.date (4*(pad w (data v)+(v.length+key w v)))
    Tile.Response x t d.1 ∧ run x (t+445) (-606)=(!d.1) ∧
      run x (t+2639) (-1571)=(!d.1 && d.2) := by
  have f : arm w (data v) false false<(memory v z).length := by
    rw [price,memory,List.length_append,List.length_replicate];omega
  have g : (memory v z)[arm w (data v) false false]=z[key w v] := by
    simp [memory,price,List.getElem_append_right,Nat.add_sub_cancel_left]
  have e := Runner.execute f
  dsimp only at e
  rw [g,time,index,price] at e
  exact e

/-- Omitting the charges on the two intermediate states drops the
known one-unit offset per pair. This version can feed a raw guard. -/
def ops : Pairs → List Op
  | [] => []
  | (p,q)::v => .write p::.write true::.write q::.charge::.write false::ops v

def program (d : Feedback.Test) (v : Pairs) : Feedback.Program :=
  [⟨.any,ops v⟩,⟨d,[.write true,.charge]⟩]

theorem accumulate (v : Pairs) : cost (ops v) false=dot v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rcases a with ⟨p,q⟩
    have h : cost (ops ((p,q)::v)) false=(p&&q).toNat+cost (ops v) false := by
      cases p <;> cases q <;> simp only [ops,cost,Op.output,Op.add,Logic.output,
        Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,Nat.zero_add]
    rw [h,dot,ih]

theorem alarm (d : Feedback.Test) (v : Pairs) (t : Nat) :
    detector.fires (run (Feedback.board [] (program d v)) t) ↔
      t=Dock.date (Feedback.contact [] (program d v)) ∧ d.take (dot v)=true := by
  rw [Feedback.alarm]
  have e : Feedback.count [] (program d v)=0 ↔ d.take (dot v)=true := by
    change cost [.write true,.charge] (d.take (cost (ops v) false))=0 ↔ _
    rw [accumulate]
    cases d.take (dot v) <;> decide
  rw [e]

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
