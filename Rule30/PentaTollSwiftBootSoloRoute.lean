import Rule30.PentaTollSwiftBootSoloDirect

/-! A different input at just one site has to reach the next copy
through the eastern region at the intervening, unchanged pickup. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Direct
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

def Through (x y : Row) (i : Int) (j : Nat) :=
  let t := 69537*j
  ∃z : Int,221≤z ∧ z≤69757 ∧ EyeLatch.Trail x y i t z ∧
    EyeLatch.Trail (run x t) (run y t) z 69537 220

theorem route {x y : Row} {i : Int} (j : Nat)
    (initial : ∀k : Int,x k≠y k ↔ k=i)
    (common : ∀k : Int,k≤220 → run x (69537*j) k=run y (69537*j) k)
    (d : seen x (j+1)≠seen y (j+1)) : Through x y i j := by
  rw [seen,seen,Nat.mul_succ,run_add,run_add] at d
  obtain ⟨z,k,p⟩ := EyeLatch.follows d
  obtain ⟨i',g,r⟩ := EyeLatch.follows k
  have id : i'=i := (initial i').mp g
  subst i'
  have u : ¬z≤220 := fun v => k (common z v)
  have := EyeLatch.bounds p
  exact ⟨z,by omega,by omega,r,p⟩

theorem Test.aPath (h : Test) (b : Bool) :
    Through (row false b) (row true b) 220 1 := by
  apply route 1 (aSite b)
  · intro k l
    by_cases g : k<220
    · exact direct.western false true (patch b) (patch b) 1 1 k g
    rw [show k=220 by omega]
    exact (h.trace false b).2.1.trans (h.trace true b).2.1.symm
  rw [(h.trace false b).2.2.1,(h.trace true b).2.2.1]
  decide

theorem Test.bPath (h : Test) (a : Bool) :
    Through (row a false) (row a true) 237 2 := by
  apply route 2 (bSite a)
  · intro k l
    by_cases g : k<220
    · exact direct.western a a (patch false) (patch true) 2 2 k g
    rw [show k=220 by omega]
    exact (h.trace a false).2.2.1.trans (h.trace a true).2.2.1.symm
  rw [(h.trace a false).2.2.2,(h.trace a true).2.2.2]
  decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Direct
