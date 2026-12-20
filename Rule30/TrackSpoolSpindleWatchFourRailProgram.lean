import Rule30.TrackSpoolSpindleWatchFourRailDelay

/-!
One instruction stream for the two-bit maps, conditional toggle,
saturating counter and alignment delay. The count operation really
uses the generated high ray, as proved in Third.Mid.branch.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
open StripPlan (Part)
set_option maxRecDepth 7000
set_option maxHeartbeats 7500000

inductive Instruction
  | apply (f : Op)
  | toggle (c : Bool)
  | count (c : Bool)
  | store (n : Nat) (c : Bool)
  | wait

namespace Instruction
def parts : Instruction → List Part
  | .apply f => compile f
  | .toggle c => Third.plate c::compile Third.rotate
  | .count c => [Third.plate c,Third.meter]
  | .store n c => Third.plate c::Delay.track n
  | .wait => [swap,swap]
def eval (q : State) : Instruction → State
  | .apply f => f q
  | .toggle c => Third.rotate (Third.result q c)
  | .count c => Third.add q c
  | .store _ c => Third.add q c
  | .wait => q
def cost : Instruction → Nat
  | .apply _ => 42
  | .toggle _ => 60
  | .count _ => 33
  | .store n _ => 18+(18*n+15)
  | .wait => 2

theorem toggleValue (a b c : Bool) :
    eval (state a b) (.toggle c)=state a (Third.target a b c) := Third.facts.2.1 a b c

variable {x : Row} {j : Int} {q : State} {ps : List Part}

theorem execute (a : Instruction) (h : Port x j q)
    (s : StripPlan.Ready x j (a.parts++ps)) :
    let z := frame x a.cost
    let r := j-↑(StripPlan.width a.parts)
    Port z r (eval q a) ∧ StripPlan.Ready z r ps := by
  cases a with
  | apply f => exact transform h s
  | toggle c =>
    rw [parts,List.cons_append] at s
    obtain ⟨_,u,v⟩ := Third.issue h s
    have e := transform u.port v
    rw [←Ruler.add,show j-29-69=j-98 by omega] at e
    exact e
  | count c =>
    rw [parts,List.cons_append,List.singleton_append] at s
    obtain ⟨_,u,v⟩ := Third.issue h s
    obtain ⟨y,z⟩ := Third.read u v
    rw [←Ruler.add,show j-29-23=j-52 by omega] at y z
    exact ⟨y.port,z⟩
  | store n c =>
    rw [parts,List.cons_append] at s
    obtain ⟨_,u,v⟩ := Third.issue h s
    obtain ⟨y,z⟩ := Delay.total n u v
    have l : StripPlan.width (parts (.store n c))=29+(32*n+23) := by
      rw [parts,StripPlan.width,Delay.track,StripPlan.width_append,Delay.length]
      change 29+(16*(2*n)+23)=_
      omega
    dsimp only
    rw [cost,Ruler.add,l,show j-↑(29+(32*n+23):Nat)=j-29-↑(32*n:Nat)-23 by omega]
    exact ⟨y.port,z⟩
  | wait =>
    rw [parts,List.cons_append,List.singleton_append] at s
    obtain ⟨u,v⟩ := h.swap s
    have e : Port (frame (frame x 1) 1) (j-2-2) (square (square q)) ∧
        StripPlan.Ready (frame (frame x 1) 1) (j-2-2) ps := u.swap v
    rw [←Ruler.add,show j-2-2=j-4 by omega,facts.2.1] at e
    exact e

end Instruction

abbrev Program := List Instruction
def plates (w : Program) := w.flatMap Instruction.parts
def width (w : Program) := StripPlan.width (plates w)
def ticks (w : Program) := (w.map Instruction.cost).sum
def value (q : State) (w : Program) := w.foldl Instruction.eval q

variable {x : Row} {j : Int} {q : State} {w v : Program} {ps : List Part}

theorem join (w v : Program) :
    ticks (w++v)=ticks w+ticks v ∧ width (w++v)=width w+width v := by
  simp [ticks,width,plates,StripPlan.width_append]
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem execute (h : Port x j q) (s : StripPlan.Ready x j (plates w++ps)) :
    Port (frame x (ticks w)) (j-↑(width w)) (value q w) ∧
    StripPlan.Ready (frame x (ticks w)) (j-↑(width w)) ps := by
  induction w generalizing x j q with
  | nil =>
    rw [show ticks []=0 by rfl,show width []=0 by rfl,Ruler.origin,Int.natCast_zero,Int.sub_zero]
    exact ⟨h,s⟩
  | cons a w ih =>
    have k : plates (a::w)=a.parts++plates w := by rw [plates,List.flatMap_cons];rfl
    rw [k,List.append_assoc] at s
    obtain ⟨u,r⟩ := a.execute h s
    have z := ih u r
    rw [show ticks (a::w)=a.cost+ticks w by simp [ticks],Ruler.add,
      show j-↑(width (a::w))=j-↑(StripPlan.width a.parts)-↑(width w) by
        unfold width;rw [k,StripPlan.width_append];omega]
    exact z

theorem prefixRun (h : Port x j q) (s : Loaded x j (plates (w++v))) :
    Port (frame x (ticks w)) (j-↑(width w)) (value q w) ∧
    Loaded (frame x (ticks w)) (j-↑(width w)) (plates v) := by
  have f (n : Nat) := s n
  have a : plates (w++v)=plates w++plates v := by simp [plates]
  rw [a] at f
  have g (n : Nat) := execute h (show StripPlan.Ready x j (plates w++(plates v++[last n])) by
    rw [←List.append_assoc];exact f n)
  exact ⟨(g 0).1,fun n => (g n).2⟩

theorem finish (h : Port x j q) (s : Loaded x j (plates w)) :
    Active (frame x (ticks w)) (j-↑(width w)) (value q w) :=
  let e := prefixRun (w:=w) (v:=[]) h (by rw [List.append_nil];exact s)
  dock e.1 e.2

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
