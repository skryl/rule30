import Rule30.CouplerStripeBankQueryMode

/-! The same proof works over any trajectory with a permanently quiet guard. No property of the eastern continuation is used. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x y : Row} {j : Int} {t : Nat}

def V (x y : Row) (j : Int) (t : Nat) :=
  Valid (ray y t (j-2)) (ray y t j) (ray x t (j-2)) (ray x t (j-1)) (ray x t j)

structure Pair (x y : Row) (j : Int) : Prop where
  west : Agree (j-3) x y
  guard : ∀t, ray y t (j-1)=false
  result : y j=answer (y (j-2)) (x (j-2)) (x (j-1)) (x j)

theorem actual (p : Pair x y j) (t : Nat) :
    let l := ray y t (j-4)
    let m := ray y t (j-2)
    let a := ray x t (j-2)
    let h := ray x t (j-1)
    let b := ray x t j
    ray x (t+1) (j-2)=tick l m a ∧
    ray x (t+1) (j-1)=tick m a h ∧
    ray x (t+1) j=tick a h b := by
  dsimp only
  rw [Carrier.advance,Carrier.advance,Carrier.advance,
    show j-2-2=j-4 by omega,show j-2-1=j-3 by omega,
    show j-1-2=j-3 by omega,show j-1-1=j-2 by omega,
    p.west.after t _ (by omega : j-4≤j-3),p.west.after t (j-3) (by omega),
    adjacent (p.guard t) (p.guard (t+1))]
  exact ⟨rfl,rfl,rfl⟩

theorem first (p : Pair x y j) : V x y j 1 := by
  obtain ⟨a,h,b⟩ := actual p 0
  obtain ⟨m,r⟩ := reference (p.guard 0) (p.guard 1)
  have e : ray y 0 j=answer (ray y 0 (j-2)) (ray x 0 (j-2)) (ray x 0 (j-1)) (ray x 0 j) := by
    simpa only [ray,run,Int.natCast_zero,Int.sub_zero] using p.result
  rw [V,a,h,b,m,r,e]
  apply beginStep

theorem later (p : Pair x y j) (v : V x y j t) :
    V x y j (t+1) ∧ ray x (t+1) j=ray y (t+1) j ∧
    (ray y t (j-2)=true → ray x (t+1) (j-1)=false) ∧
    (ray x t (j-1)=false → ray x (t+1) (j-1)=false) := by
  obtain ⟨a,h,b⟩ := actual p t
  obtain ⟨m,r⟩ := reference (p.guard t) (p.guard (t+1))
  rw [V,a,h,b,m,r]
  exact nextStep _ _ _ _ _ _ v

theorem locked (p : Pair x y j) (u : Nat) : V x y j (u+1) := by
  induction u with
  | zero => exact first p
  | succ u ih => exact (later p ih).1

theorem track (p : Pair x y j) (l : 2≤t) : ray x t j=ray y t j := by
  obtain ⟨k,rfl⟩ : ∃k,t=k+1+1 := ⟨t-2,by omega⟩
  exact (later p (locked p k)).2.1

theorem repaired (p : Pair x y j) (u : Nat) (e : ray y (u+1) (j-2)=true) :
    Agree j (ray x (u+2)) (ray y (u+2)) := by
  have h := (later p (locked p u)).2.2.1 e
  have a : ray x (u+2) (j-2)=ray y (u+2) (j-2) := by
    rcases locked p (u+1) with r|r
    · exact r.1
    simp [h] at r
  intro i l
  rcases (show i≤j-3 ∨ i=j-2 ∨ i=j-1 ∨ i=j by omega) with b|rfl|rfl|rfl
  · exact p.west.after _ _ b
  · exact a
  · exact h.trans (p.guard (u+2)).symm
  exact track p (by omega)

end Rule30.WriteChain.Bank.Query
