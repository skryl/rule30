import Rule30.CouplerStripeSelectTrailReset

/-! The receiver emits a constant seven-cell word. Four ticks later it emits a new literal command using the earlier P. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

def second := mode false false false

def stripe (p z : Bool) : Nat := (if p then 526 else 910)+1024*z.toNat

def face (t : Nat) := match t with
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | _ => 0

def Wall (x : Row) (j : Int) :=
  ∀t,t<4 → Match (right x t) j (face t) 2

structure Exit (x : Row) (j : Int) (p : Bool) : Prop where
  quiet : Wall x j
  zero : right x 4 j=false
  command : Command (right x 4) (j+1) (!p)

theorem pack {x : Row} {j : Int} {p : Bool}
    (h : Match x j (output second true) 7) (a : Trail.Tail x j true p) :
    Match x j (stripe p (x (j+10))) 11 := by
  intro k l
  have u (b z : Bool) (i : Fin 7) :
      (output second true).testBit i.val=(stripe b z).testBit i.val := by
    decide +revert +kernel
  by_cases e : k<7
  · exact (h k e).trans (u p _ ⟨k,e⟩)
  have b (q z : Bool) : (stripe q z).testBit 7=(!q) ∧
      (stripe q z).testBit 8=(!q) ∧ (stripe q z).testBit 9=true ∧
      (stripe q z).testBit 10=z := by decide +revert +kernel
  obtain ⟨f,g,c,d⟩ := b p (x (j+10))
  rcases (show k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with r|r|r|r <;> subst k
  · exact a.1.trans f.symm
  · exact a.2.1.trans g.symm
  · exact a.2.2.trans c.symm
  exact d.symm

theorem turn {x : Row} {j : Int} {p z : Bool}
    (h : Match x j (stripe p z) 11) : Exit x j p := by
  have w (a b : Bool) (t : Fin 4) (k : Fin 2) :
      (evolve (stripe a b) t.val).testBit k.val=(face t.val).testBit k.val := by
    decide +revert +kernel
  have e (a b : Bool) :
      (evolve (stripe a b) 4).testBit 0=false ∧
      (evolve (stripe a b) 4).testBit 1=(!a) ∧
      (evolve (stripe a b) 4).testBit 2=true := by decide +revert +kernel
  obtain ⟨a,b,c⟩ := e p z
  refine ⟨?_,?_,?_,?_⟩
  · intro t l k u
    exact (sound h t k (by omega)).trans (w p z ⟨t,l⟩ ⟨k,u⟩)
  · simpa using (sound h 4 0 (by decide)).trans a
  · exact (sound h 4 1 (by decide)).trans b
  rw [show j+1+1=j+2 by omega]
  exact (sound h 4 2 (by decide)).trans c

end Rule30.WriteChain.Select.Return
