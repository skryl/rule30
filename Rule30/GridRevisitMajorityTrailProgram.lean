import Rule30.GridRevisitMajorityTrailSeparate

/-!
Programs push one bit every 48 ticks. A push retains the previous three newest bits and keeps the full independent pulse count, including zero.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

def program : List Bool → Tape → Tape
  | [],s => s
  | z::v,s => slot z (program v s)

def evolve : Word → List Bool → Word
  | r,[] => r
  | r,z::v => evolve (change r z) v

def load (v : List Bool) (s : Tape) := init (program v s)

theorem tipChange (r : Word) (z : Bool) :
    last (tip (change r z))=z ∧ first (tip (change r z))=last (tip r) := by
  decide +revert +kernel

theorem retain (r : Word) (a b c d : Bool) :
    (evolve r [a,b,c,d]).val=8*a.toNat+4*b.toNat+2*c.toNat+d.toNat := by
  decide +revert +kernel

theorem program_append (v w : List Bool) (s : Tape) :
    program (v++w) s=program v (program w s) := by
  induction v with
  | nil => rfl
  | cons b v h => simp only [List.cons_append,program,h]

theorem evolve_append (r : Word) (v w : List Bool) :
    evolve r (v++w)=evolve (evolve r v) w := by
  induction v generalizing r with
  | nil => rfl
  | cons b v h => simp only [List.cons_append,evolve,h]

variable {bits : List Bool}

theorem execute (hn : 2≤n) (h : Ready x n i r) (d : drop x n=program bits s) :
    let y:=steps x (48*bits.length)
    let m:=n+76*bits.length
    Ready y m i (evolve r bits) ∧ drop y m=s := by
  induction bits generalizing x n r with
  | nil => exact ⟨h,d⟩
  | cons b v t =>
    rw [program] at d
    obtain ⟨a,p⟩ := write hn h d
    have g := t (by omega) a p
    dsimp only at g ⊢
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 48,steps_add,evolve,
      show n+76*(v.length+1)=n+76+76*v.length by omega]
    exact g

theorem orbit (hn : 2≤n) (h : Running x n i false) (d : drop x n=load bits s) :
    let y:=steps x (240+48*bits.length)
    let m:=n+380+76*bits.length
    Ready y m i (evolve 0 bits) ∧ drop y m=s := by
  obtain ⟨a,p⟩ := beginRun hn h d
  dsimp only
  rw [steps_add]
  exact execute (by omega) a p

theorem output_pair (r : Word) (x y : Bool) :
    output (tip (evolve r [x,y]))=(!y, !x && y) := by
  simp only [evolve,output,(tipChange _ _).1,(tipChange _ _).2]

theorem combine (hn : 2≤n) (h : Ready x n i r) (a b : Bool)
    (d : drop x n=program [a,b] (exit s)) :
    Delayed (steps x 252) (n+370) i (Field.Pair.label (!b, !a && b)) ∧
      drop (steps x 252) (n+370)=s := by
  obtain ⟨q,w⟩ := execute hn h d
  have y := handoff (by omega) q w
  rw [←steps_add,output_pair] at y
  exact y

end Trail

end Rule30.Grid.Revisit.Majority
