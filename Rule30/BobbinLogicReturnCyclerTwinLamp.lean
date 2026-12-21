import Rule30.BobbinLogicReturnCyclerTwinStage

/-!
A single label 2 at the front of the initial word survives every
completed transition and exposes the selected bit on sweep 43.
Its entering phases are delivered by the program itself.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Action (act below)
open Drift (Sends)
open Calls.Tail (fixed idle)
set_option Elab.async false
set_option maxRecDepth 18000

def lead (r : Digit) (o : Op) := wait true r ++ [emit o.showBit]

theorem retained (o : Op) {r : Digit} (e : Legal r) :
    Sends (marker r o) [2] (marker r o) [2] :=
  (quiet true e).thenRun ((both o.showBit).thenRun (fixed _))

theorem offered (o : Op) {r : Digit} (e : Legal r) :
    Sends (lead r o) [2] (lead r o) [mark o.showBit] :=
  (quiet true e).thenRun (showFirst _)

theorem split (r : Digit) (o : Op) :
    (lead r o).length=42 ∧ ∃ z, marker r o=lead r o ++ emit o.showBit :: z := by
  have h : tell o.showBit=[emit o.showBit,emit o.showBit] := by
    cases o.showBit <;> rfl
  refine ⟨by rw [lead,List.length_append,(labels r).1];rfl,
    idle (5+(Five.factor o.scale).length),?_⟩
  simp only [marker,lead,h,List.append_assoc,List.cons_append,List.nil_append]

theorem cut {x y w : Tape} {p q a : Digit}
    (h : p::act w (x++a::y)=(x++a::y)++[q]) :
    p::act w x=x++[a] := by
  have g : (p::act w x)++act (below w x) (a::y)=(x++[a])++(y++[q]) := by
    rw [Action.extend,List.append_assoc] at h
    rw [List.cons_append,List.append_assoc]
    exact h
  exact List.append_inj_left g (by rw [List.length_cons,Action.length,List.length_append];rfl)

def board (w : Tape) : State := ⟨4,[2] ++ w⟩

theorem display {o : Op} {r : Digit} {w : Tape}
    (g : act w (marker r o)=close r o) (e : Legal r) :
    turns (board w) (cost o) = board (below w (marker r o)) ∧
    (turns (board w) 42).ones = mark o.showBit :: below w (lead r o) := by
  have a := retained o e
  have z : 4 :: act ([2] ++ w) (marker r o)=marker r o ++ [4] :=
    by rw [Action.append,a.1,g,(openings true r o).1]
  have t := Scale.closes z
  rw [Action.below.product,a.1,a.2,markerSize] at t
  refine ⟨t,?_⟩
  obtain ⟨l,b,i⟩ := split r o
  rw [i] at z
  have v := Scale.closes (cut z)
  have j := offered o e
  rw [Action.below.product,j.1,j.2,l] at v
  rw [board,v]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
