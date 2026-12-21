import Rule30.BobbinRelayRailTwinQuartetSwapA
import Rule30.BobbinRelayRailTwinQuartetSwapB
import Rule30.BobbinRelayRailTwinQuartetSwapC
import Rule30.BobbinRelayRailTwinQuartetSwapD
import Rule30.BobbinRelayRailTwinQuartetTurnA
import Rule30.BobbinRelayRailTwinQuartetTurnB
import Rule30.BobbinRelayRailTwinQuartetTurnC
import Rule30.BobbinRelayRailTwinQuartetTurnD
import Rule30.BobbinRelayRailTwinQuartetCarryA
import Rule30.BobbinRelayRailTwinQuartetCarryB
import Rule30.BobbinRelayRailTwinQuartetCarryC
import Rule30.BobbinRelayRailTwinQuartetCarryD
import Rule30.BobbinRelayRailTwinQuartetMergeA
import Rule30.BobbinRelayRailTwinQuartetMergeB
import Rule30.BobbinRelayRailTwinQuartetMergeC
import Rule30.BobbinRelayRailTwinQuartetMergeD

/-!
Finite clocked programs use a common western preparation for every
input label and upper count. Each instruction restores a complete
marker and the requested, arbitrarily long continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem checkedOp (g : Op) (j : Label) : g.OK j := by
  cases g <;> cases j
  · exact SwapA.verified
  · exact SwapB.verified
  · exact SwapC.verified
  · exact SwapD.verified
  · exact TurnA.verified
  · exact TurnB.verified
  · exact TurnC.verified
  · exact TurnD.verified
  · exact CarryA.verified
  · exact CarryB.verified
  · exact CarryC.verified
  · exact CarryD.verified
  · exact MergeA.verified
  · exact MergeB.verified
  · exact MergeC.verified
  · exact MergeD.verified

def span : List Op → Nat
  | [] => 0
  | g::u => g.span + span u

def ticks : List Op → Nat
  | [] => 0
  | g::u => g.time + ticks u

def load : List Op → Tape → Tape
  | [],s => s
  | g::u,s => g.slot (load u s)

def label : List Op → Label → Label
  | [],j => j
  | g::u,j => label u (g.next j)

def raise : List Op → Label → Nat
  | [],_ => 0
  | g::u,j => g.plus j + raise u (g.next j)

theorem load_append (v w : List Op) (s : Tape) :
    load (v++w) s=load v (load w s) := by
  induction v with
  | nil => rfl
  | cons g v ih => rw [List.cons_append,load,ih,load]

theorem label_append (v w : List Op) (j : Label) :
    label (v++w) j=label w (label v j) ∧
    raise (v++w) j=raise v j+raise w (label v j) := by
  induction v generalizing j with
  | nil => simp [label,raise]
  | cons g v ih =>
    simp only [List.cons_append,label,raise,(ih (g.next j)).1,(ih (g.next j)).2,Nat.add_assoc, true_and]

theorem size_append (v w : List Op) :
    span (v++w)=span v+span w ∧ ticks (v++w)=ticks v+ticks w := by
  induction v with
  | nil => simp [span,ticks]
  | cons g v ih => simp only [List.cons_append,span,ticks,ih.1,ih.2,Nat.add_assoc, true_and]

variable {x s : Tape} {n i : Nat} {j : Label}

theorem execute (u : List Op) (h : AtLabel x n i j) (d : drop x n=load u s) :
    AtLabel (steps x (ticks u)) (n+span u) (i+raise u j) (label u j) ∧
    drop (steps x (ticks u)) (n+span u)=s := by
  induction u generalizing x n i j with
  | nil => exact ⟨h,d⟩
  | cons g u ih =>
    obtain ⟨a,e⟩ := Op.use (checkedOp g j) h (show drop x n=g.slot (load u s) from d)
    rw [ticks,span,raise,label,steps_add,←Nat.add_assoc,←Nat.add_assoc i]
    exact ih a e

theorem visit (u v : List Op) (h : AtLabel x n i j) (d : drop x n=load (u++v) s) :
    AtLabel (steps x (ticks u)) (n+span u) (i+raise u j) (label u j) ∧
    drop (steps x (ticks u)) (n+span u)=load v s := by
  rw [load_append] at d
  exact execute u h d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
