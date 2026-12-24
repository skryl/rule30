import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow

/-! Agreement of two adjacent traces for d+1 ticks
determines the cell d sites below them. The same argument
pulls period two back to that cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray)

variable {x y : Row} {i h : Int} {s t u : Nat}

theorem previous (a : ray x u (i+1)=ray y u (i+1))
    (b : ray x u (i+2)=ray y u (i+2))
    (c : ray x (u+1) (i+2)=ray y (u+1) (i+2)) : ray x u i=ray y u i := by
  rw [Carrier.advance,Carrier.advance,show i+2-2=i by omega,show i+2-1=i+1 by omega,
    a,b] at c
  exact (show ∀a b c d : Bool,localRule a c d=localRule b c d → a=b by decide) _ _ _ _ c

theorem lower (d : Nat) (e : ∀u : Nat,s≤u → u≤s+d →
    ray x u (h+↑d)=ray y u (h+↑d) ∧ ray x u (h+↑d+1)=ray y u (h+↑d+1)) :
    ray x s h=ray y s h := by
  induction d with
  | zero => simpa using (e s (Nat.le_refl _) (by omega)).1
  | succ d ih =>
    simp only [Int.natCast_succ,←Int.add_assoc,show h+↑d+1+1=h+↑d+2 by omega] at e
    apply ih
    intro u a b
    have g := e u a (by omega)
    exact ⟨previous g.1 g.2 (e (u+1) (by omega) (by omega)).2,g.1⟩

theorem lowerTwo (d : Nat) (e : ∀u : Nat,s≤u → u≤s+d →
    ray x (u+2) (h+↑d)=ray x u (h+↑d) ∧ ray x (u+2) (h+↑d+1)=ray x u (h+↑d+1)) :
    ray x (s+2) h=ray x s h := by
  have g : ray (ray x 2) s h=ray x s h := by
    apply lower d
    intro u a b
    rw [←Carrier.add,Nat.add_comm 2 u]
    exact e u a b
  rwa [←Carrier.add,Nat.add_comm 2 s] at g

theorem distinct (a : steady x y i s t)
    (z : mask x y s i=true ∨ mask x y s (i+1)=true) (l : s≤u) (r : u≤t) :
    ray x u i≠ray y u i ∨ ray x u (i+1)≠ray y u (i+1) := by
  have e (j : Int) (v : i≤j) (w : j≤i+4) (f : mask x y s j=true) :
      ray x u j≠ray y u j := by
    have g := (a u l r j v w).trans f
    intro q
    simp [mask,q] at g
  exact z.imp (e _ (by omega) (by omega)) (e _ (by omega) (by omega))

theorem swap (a : steady x y i s t)
    (z : mask x y s i=true ∨ mask x y s (i+1)=true) (l : s≤u) (r : u+2≤t) :
    ray x (u+1) (i+3)=ray y u (i+3) ∧ ray x (u+1) (i+4)=ray y u (i+4) ∧
    ray y (u+1) (i+3)=ray x u (i+3) ∧ ray y (u+1) (i+4)=ray x u (i+4) := by
  apply swapped (distinct a z l (by omega))
  all_goals rw [a _ (by omega) (by omega) _ (by omega) (by omega),
    a u l (by omega) _ (by omega) (by omega)]

theorem twice (a : steady x y i s t)
    (z : mask x y s i=true ∨ mask x y s (i+1)=true) (l : s≤u) (r : u+3≤t) :
    ray x (u+2) (i+3)=ray x u (i+3) ∧ ray x (u+2) (i+4)=ray x u (i+4) := by
  have b := swap a z l (by omega)
  have c := swap a z (u:=u+1) (by omega) (by omega)
  exact ⟨c.1.trans b.2.2.1,c.2.1.trans b.2.2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
