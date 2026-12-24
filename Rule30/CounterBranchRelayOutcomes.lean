import Rule30.CounterBranchRelayRail
import Rule30.CounterBranchRelayCompute

/-! The three-input gate, both protected digits, and the pathways forcing their positions are all on one initial row. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def time : Nat := 46224

structure Outcome (q r s : Bool) : Prop where
  near : Path (ray (input q r s) time) 6 1 (lower (q && r))
  far : Rail (ray (input q r s) time) 12 (upper (q && r) s)
  route : (q && r)=true →
    Path (ray (input q r s) time) 12 1577 (upper (q && r) s)
  low : ray (input q r s) time 1=(q && r)
  conjunction : ray (input q r s) time 1580=(q && r && s)
  stored : ray (input q r s) time (upper (q && r) s)=mux q r s
  selected : (q && r)=true → ray (input q r s) (time+6) 1577=s

variable {q r s : Bool} {w : Nat}

theorem outcome (x : holds (word q r s) time w) (g : check q r s w=true) : Outcome q r s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,k⟩,u⟩ := g
  have i : 1<lower (q && r) ∧ lower (q && r)≤22501 := by unfold lower;split <;> decide
  have j : 1577<upper (q && r) s ∧ upper (q && r) s≤22501 := by
    unfold upper;split <;> cases s <;> decide
  have m : time%6=0 := by decide
  have z := rail x m (by decide : 12%6=0) (by decide) j.2 b
  refine ⟨forced x m (rail x m (by decide) (by decide) i.2 a) i.1 i.2 c,z,?_,
    (read x (j:=1) (by decide)).trans e,(read x (j:=1580) (by decide)).trans f,
    (read x (show upper (q && r) s≤22508 by omega)).trans k,?_⟩
  · intro v
    apply forced x m z j.1 j.2
    simpa only [v,Bool.not_true,Bool.false_or] using d
  intro v
  apply (read (several x m 6) (j:=1577) (by decide)).trans
  simpa only [v,Bool.not_true,Bool.false_or,beq_iff_eq] using u

theorem result (q r : Bool) :
    (∀s,Outcome q r s) ∧
    Agree (↑(common (q && r))-1) (ray (input q r false) time) (ray (input q r true) time) := by
  have h := verified q r
  simp only [checked,test,Bool.and_eq_true,beq_iff_eq] at h
  have a (s : Bool) : holds (word q r s) time (blocks (word q r s) 7704) := play _ _
  refine ⟨?_,same (a false) (a true) rfl h.2 (by unfold common;split <;> decide)⟩
  intro s
  cases s
  · exact outcome (a _) h.1.1.1.1
  exact outcome (a _) h.1.1.1.2

end Rule30.CounterBranch.Relay
