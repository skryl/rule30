import Rule30.BobbinLogicTailValuationTest

/-! The fixed-clock search asks only for outgoing cursors. The
residual controller can change completely. A subsequent asynchronous
meeting suffices for any residual which passes that first check. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation.Test
open Tail Tail.Trio
open Ages.Fold (root image translate)
open Action (act below rep)
open Radix (Register)
set_option Elab.async false
set_option maxRecDepth 12000

def fromPhase (i : Site) : Digit := match i.val with | 0 => 1 | 1 => 2 | _ => 3
def controls (s : Phase) (i : Site) (w : Tape) :=
  act (Normal.move (fromPhase i) w) (Branch.signal (op s) i).tail=
    (Branch.exit (op s) i).tail

/-- The exact finite condition searched by tail_meet.cpp. -/
theorem normalized (s : Phase) (i : Site) (c : Tape) :
    act c (Branch.signal (op s) i)=Branch.exit (op s) i ↔
      root c=1 ∧ controls s i (image c) := by
  have a : Branch.signal (op s) i=
      fromPhase i::(Branch.signal (op s) i).tail := by cases s <;> decide +revert
  have b : Branch.exit (op s) i=
      (fromPhase i+1)::(Branch.exit (op s) i).tail := by clear a;cases s <;> decide +revert
  have q : ∀p r : Digit,p+r=p+1 ↔ r=1 := by decide
  rw [a,b,Action.act,translate,List.cons.injEq]
  exact and_congr_left' (q _ _)

def Drives (s : Phase) (c : Tape) :=
  ∀i,(s≠.scale ∨ i≠1) → act c (Branch.signal (op s) i)=Branch.exit (op s) i

theorem necessary {c : Phase → Tape} (h : Fits c) (s : Phase) : Drives s (c s) :=
  fun i a => (h s i a).1

def residue (s : Phase) (i : Site) (c : Tape) : Register :=
  ⟨0,[],rep unit (Branch.factor (op s i)),below c (Branch.signal (op s) i)⟩

theorem clock {s : Phase} {i : Site} {c : Tape}
    (g : act c (Branch.signal (op s) i)=Branch.exit (op s) i) (n : Nat) :
    turns (board c (5*n+digit i)) (Branch.duration (op s))=
      Radix.input (residue s i c) n := by
  have w : 0::(entering i).tail=entering i := by clear g;decide +revert
  have k : Drift.Sends (Branch.signal (op s) i) c (Branch.exit (op s) i)
      (below c (Branch.signal (op s) i)) := ⟨g,rfl⟩
  have h := (Branch.population (op s) i n).join k
  have e : 0::Branch.exit (op s) i=Branch.input (op s) i++[0] := by
    rw [Branch.exit,Branch.input,←List.cons_append,←List.cons_append,w]
  have z := Scale.closes (p:=0) (q:=0) (i:=Branch.input (op s) i)
    (a:=(board c (5*n+digit i)).ones)
    (by change 0::Action.act _ _=_; exact (congrArg (List.cons 0) h.1).trans e)
  rw [Branch.timing] at z
  have a := h.2
  rw [rep.mul] at a
  exact z.trans (congrArg (fun u => (⟨0,u⟩ : State)) a)

theorem asynchronous {c : Phase → Tape} (h : ∀s,Drives s (c s))
    (g : ∀s i,(s≠.scale ∨ i≠1) → AffineTest.Agree (residue s i (c s))
      (AffineTest.after op next result (register c) s i)) : Joins (register c) := by
  intro s i l n
  obtain ⟨u,v,e⟩ := g s i l n
  refine ⟨Branch.duration (op s)+u,v,?_⟩
  rw [←AffineTest.start,ordinary,turns.add,clock (h s i l)]
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation.Test
