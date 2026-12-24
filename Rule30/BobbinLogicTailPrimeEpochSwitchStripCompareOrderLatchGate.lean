import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchData

/-! The two pulse operands meet at a literal Rule 30 gate.
Its output becomes the left input to the second physical write.
The result reappears in the target slot at the next entrance. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (ray)
variable {x : Row} {q s : Bool}

private theorem tail (q s : Bool) :
    (data q s).drop 13=[false,!q,s,true] := by decide +revert +kernel

theorem sites (h : ready x q s) :
    x 1=q ∧ x 14=false ∧ x 15=(!q) ∧ x 16=s ∧ x 17=true := by
  have v := beginAt h.2 13
  rw [tail] at v
  exact ⟨h.1.2.1,v.1,v.2.1,v.2.2.1,v.2.2.2.1⟩

theorem input (h : ready x q s) :
    ray x 1 16=(!q || s) ∧ ray x 1 17=q ∧ ray x 1 18=(!s) := by
  obtain ⟨_,a,b,c,d⟩ := sites h
  change localRule (x 14) (x 15) (x 16)=_ ∧ localRule (x 15) (x 16) (x 17)=_ ∧
    localRule (x 16) (x 17) (x 18)=_
  rw [a,b,c,d]
  simp [localRule]

def acts (x : Row) (t : Nat) (i : Int) (q s : Bool) :=
  ray x t (i+1)=q ∧ ray x t (i+14)=false ∧ ray x t (i+15)=(!q) ∧
  ray x t (i+16)=s ∧ ray x t (i+17)=true ∧
  ray x (t+1) (i+16)=(!q || s) ∧ ray x (t+1) (i+17)=q ∧
  ray x (t+1) (i+18)=(!s) ∧
  ray x (t+2) (i+18)=(s ^^ q) ∧
  ray x (t+5) (i+3)=(!q) ∧ ray x (t+5) (i+18)=(s ^^ q)

theorem write (h : ready x q s) : acts x 0 0 q s := by
  obtain ⟨a,b,c,d,e⟩ := sites h
  obtain ⟨f,g,k⟩ := input h
  have y := sites (move h)
  refine ⟨a,b,c,d,e,f,g,k,?_,y.1,y.2.2.2.1⟩
  change localRule (ray x 1 16) (ray x 1 17) (ray x 1 18)=(s ^^ q)
  rw [f,g,k]
  cases q <;> cases s <;> rfl

def state (q s : Bool) : Nat → Bool × Bool
  | 0 => (q,s)
  | m+1 =>
    let p := state q s m
    (!p.1,p.2 ^^ p.1)

theorem forever (h : ready x q s) (m : Nat) :
    ready (Wake.view x m) (state q s m).1 (state q s m).2 := by
  induction m with
  | zero => rw [Wake.zero];exact h
  | succ m ih => rw [←Wake.plus];exact move ih

theorem cycle (q s : Bool) (m : Nat) :
    state q s (m+2)=((state q s m).1,!(state q s m).2) ∧
      state q s (m+4)=state q s m := by
  have f (a b : Bool) : state a b 2=(a,!b) ∧ state a b 4=(a,b) := by decide +revert
  simp only [state]
  exact f _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
