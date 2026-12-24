import Rule30.CouplerStripeSelectGateLogic

/-! Regardless of the two live inputs, each program gives a common four-tick boundary and a literal answer with a high marker. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def baseline (f : Table) := frame f 38

set_option maxHeartbeats 7000000 in
theorem common (f : Table) (c p z : Bool) (t : Nat) (h : t<4) :
    observe (frame f (slot c p z)) t=observe (baseline f) t := by
  rw [←represent f]
  have g (a b e d i j k : Bool) (s : Fin 4) :
      observe (frame (chart a b e d) (slot i j k)) s.val=
        observe (baseline (chart a b e d)) s.val := by
    decide +revert +kernel
  exact g _ _ _ _ _ _ _ ⟨t,h⟩

def Wall (f : Table) (x : Row) (j : Int) :=
  ∀t,t<4 → Match (right x t) j (observe (baseline f) t) 2

theorem points {x : Row} {j : Int} {v : Nat} (h : Match x j v 10)
    (t : Nat) (l : t≤4) : Match (right x t) j (observe v t) 2 := by
  intro k u
  rw [observe,show 4=2^2 by rfl,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact sound h t k (by omega)

theorem wall {x : Row} {j : Int} {f : Table} {c p z : Bool}
    (h : Match x j (frame f (slot c p z)) 10) : Wall f x j := by
  intro t u
  rw [←common f c p z t u]
  exact points h t (by omega)

theorem answer {x : Row} {j : Int} {f : Table} {c p z : Bool}
    (h : Match x j (frame f (slot c p z)) 10) :
    Command (right x 4) j (f c p) := by
  have g := points h 4 (by decide)
  rw [lookup] at g
  have a (b : Bool) : (2+b.toNat).testBit 0=b ∧
      (2+b.toNat).testBit 1=true := by cases b <;> decide
  have b := (g 0 (by decide)).trans (a _).1
  rw [Int.natCast_zero,Int.add_zero] at b
  exact ⟨b,(g 1 (by decide)).trans (a _).2⟩

end Rule30.WriteChain.Select.Gate
