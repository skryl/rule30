import Rule30.CouplerStripeQuartetCarryJoin

/-! A split on the target selects opposite kinds of operation a
tick later. One operation retains the previous memory distinction,
the other is a constant function. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def operation (x : Row) (k : Int) (t : Nat) : Bool → Bool :=
  Weft.gate ((word x k t).2,target x k t)

def Retains (x : Row) (k : Int) (t : Nat) :=
  operation x k t false≠operation x k t true

theorem uses (x : Row) (k : Int) (t : Nat) :
    memory x k (t+1)=operation x k t (memory x k t) := nextCell _ _ _

theorem retains (x : Row) (k : Int) (t : Nat) : Retains x k t ↔ target x k t=false := by
  unfold Retains operation Weft.gate
  dsimp only
  cases target x k t <;> cases (word x k t).2 <;> decide

theorem Split.choose {x y : Row} {k l : Int} {s t : Nat} (h : Split x y k l s t) :
    (Retains x k (s+1) ↔ ¬Retains y l (t+1)) ∧
    memory x k (s+2)=operation x k (s+1) (memory x k (s+1)) ∧
    memory y l (t+2)=operation y l (t+1) (memory y l (t+1)) := by
  refine ⟨?_,uses x k (s+1),uses y l (t+1)⟩
  rw [retains,retains]
  exact (show ∀a b : Bool,a≠b → (a=false ↔ ¬b=false) by decide) _ _ h.2.2

end Rule30.WriteChain.Quartet
