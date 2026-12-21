import Rule30.BobbinLogicReturnCyclerTwinStage

/-!
A positive group before the program follows its entering phases
without changing them. One of its two high labels is exposed on
sweep 42. The group passes through the same arithmetic as the west
input. Divisibility by 25 supplies a known number of future reads.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Five (base store)
open Action (act below)
open Reel (ticks)
open Drift (Sends)
open Calls.Tail (fixed idle)
set_option Elab.async false
set_option maxRecDepth 18000

def reserve (left : Bool) (n : Nat) := if left then store n else ticks 2 n
def multiplier (left : Bool) (o : Op) := if left then o.scale else 25
def portion (left : Bool) (n : Nat) := if left then n else 25*n
def lead (left : Bool) (r : Digit) (o : Op) :=
  (if left then base r else wait true r) ++ [emit o.showBit]

theorem groups (r : Digit) (n : Nat) :
    Sends (base r) (store (25*n)) (base r) (ticks 2 n) := by
  rw [store,Action.rep.mul]
  exact Scale.copies (Five.group r) n

theorem reserveStep (left : Bool) (o : Op) {r : Digit} (e : Legal r) (n : Nat) :
    Sends (enter left r o) (reserve left (25*n)) (enter left r o)
      (reserve (!left) (multiplier left o*n)) := by
  cases left
  · exact load true o e (25*n)
  · have g : Sends (update o) [2] (update o) (ticks 2 o.scale) :=
      ((both o.showBit).thenRun (fixed 5)).thenRun (Five.scalar o.scale)
    have v : Sends (update o) (ticks 2 n) (update o) (ticks 2 (o.scale*n)) := by
      rw [ticks,ticks,Action.rep.mul]
      exact Scale.copies g _
    exact (groups r n).thenRun v

theorem reserveLead (left : Bool) (o : Op) {r : Digit} (e : Legal r) (n : Nat) :
    Sends (lead left r o) (reserve left (25*n)) (lead left r o)
      (ticks (mark o.showBit) (portion left n)) := by
  cases left
  · exact Drift.Sends.thenRun (Scale.copies (quiet true e) (25*n))
      (Scale.copies (showFirst o.showBit) (25*n))
  · exact (groups r n).thenRun (Scale.copies (showFirst o.showBit) n)

theorem split (left : Bool) (r : Digit) (o : Op) :
    (lead left r o).length=42 ∧
    ∃ z, enter left r o=lead left r o ++ emit o.showBit :: z := by
  have h : tell o.showBit=[emit o.showBit,emit o.showBit] := by
    cases o.showBit <;> rfl
  cases left
  · refine ⟨by rw [lead,if_neg (by decide),List.length_append,(labels r).1];rfl,
      idle (Five.factor o.scale).length ++ Five.renew,?_⟩
    simp only [enter,lead,Bool.false_eq_true,if_false,passive,promote,h,List.append_assoc,
      List.cons_append,List.nil_append]
  · refine ⟨by rw [lead,if_pos rfl,List.length_append,(Five.headers r).1];rfl,
      idle 5 ++ Five.factor o.scale,?_⟩
    simp only [enter,lead,if_true,active,update,h,List.append_assoc,
      List.cons_append,List.nil_append]

theorem cut {x y w : Tape} {p q a : Digit}
    (h : p::act w (x++a::y)=(x++a::y)++[q]) :
    p::act w x=x++[a] := by
  have g : (p::act w x)++act (below w x) (a::y)=(x++[a])++(y++[q]) := by
    rw [Action.extend,List.append_assoc] at h
    rw [List.cons_append,List.append_assoc]
    exact h
  exact List.append_inj_left g (by rw [List.length_cons,Action.length,List.length_append];rfl)

def board (left : Bool) (n : Nat) (w : Tape) : State := ⟨4,reserve left n ++ w⟩

theorem display {left : Bool} {o : Op} {r : Digit} {w : Tape}
    (g : act w (enter left r o)=close left r o) (e : Legal r) (n : Nat) :
    turns (board left (25*n) w) (cost o) =
      board (!left) (multiplier left o*n) (below w (enter left r o)) ∧
    (turns (board left (25*n) w) 42).ones =
      ticks (mark o.showBit) (portion left n) ++ below w (lead left r o) := by
  have a := reserveStep left o e n
  have z : 4 :: act (reserve left (25*n) ++ w) (enter left r o)=enter left r o ++ [4] :=
    by rw [Action.append,a.1,g,(openings left r o).1]
  have t := Scale.closes z
  rw [Action.below.product,a.1,a.2,(fit left r o).1] at t
  refine ⟨t,?_⟩
  obtain ⟨l,b,i⟩ := split left r o
  rw [i] at z
  have v := Scale.closes (cut z)
  have j := reserveLead left o e n
  rw [Action.below.product,j.1,j.2,l] at v
  rw [board,v]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
