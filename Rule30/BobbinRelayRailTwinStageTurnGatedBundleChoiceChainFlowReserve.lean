import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSeparation

/-! Put all halting instructions at a single extra label. This handles arbitrary finite two-counter interpreters, including ones with several halt labels. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Reserve

variable {m : Nat} (P : Fin m → Two.Instr (Fin m))

def endLabel (m : Nat) : Fin (m+1) := ⟨m,by omega⟩

def redirect (q : Fin m) : Fin (m+1) :=
  if P q=.halt then endLabel m else q.castSucc

def lift (s : Two.Config (Fin m)) : Two.Ray.State m := ⟨redirect P s.pc,s.x,s.y⟩

def instruction : Two.Instr (Fin m) → Two.Instr (Fin (m+1))
  | .incX q => .incX (redirect P q)
  | .incY q => .incY (redirect P q)
  | .decX n z => .decX (redirect P n) (redirect P z)
  | .decY n z => .decY (redirect P n) (redirect P z)
  | .halt => .incX (endLabel m)

def program : Two.Ray.Table m := fun q =>
  if h : q.val<m then instruction P (P ⟨q.val,h⟩) else .halt

theorem proper : reserved (program P) := by
  intro q
  unfold program
  split
  · rename_i h
    cases P ⟨q.val,h⟩ <;> simp [instruction] <;> omega
  have := q.isLt
  exact iff_of_true rfl (by omega)

theorem last (s : Two.Config (Fin m)) :
    Two.stopped (program P) (lift P s) ↔ Two.stopped P s := by
  rw [Two.stopped,proper,lift,Two.stopped,redirect]
  dsimp only
  split
  · exact iff_of_true rfl (by assumption)
  have := s.pc.isLt
  exact iff_of_false (show s.pc.val≠m by omega) (by assumption)

theorem live (q : Fin m) (h : P q≠.halt) :
    program P (redirect P q)=instruction P (P q) := by
  rw [redirect,if_neg h,program,dif_pos (show q.castSucc.val<m from q.isLt)]
  rfl

theorem step (s : Two.Config (Fin m)) :
    Two.step (program P) (lift P s)=lift P (Two.step P s) := by
  by_cases h : P s.pc=.halt
  · have d := (last P s).mpr h
    rw [Two.stopped] at d
    rw [Two.step,d,Two.step,h]
  rw [Two.step,show program P (lift P s).pc=instruction P (P s.pc) from live P _ h,Two.step]
  cases e : P s.pc with
  | halt => exact False.elim (h e)
  | incX | incY => rfl
  | decX | decY =>
    simp only [instruction,lift]
    split <;> rfl

theorem run (s : Two.Config (Fin m)) (n : Nat) :
    iterateSource (Two.step (program P)) (lift P s) n=
      lift P (iterateSource (Two.step P) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,step,ih,iterateSource]

theorem halting (s : Two.Config (Fin m)) :
    Halts (Two.step (program P)) (Two.stopped (program P)) (lift P s) ↔
      Halts (Two.step P) (Two.stopped P) s := by
  apply exists_congr
  intro n
  rw [run,last]

end Reserve

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
