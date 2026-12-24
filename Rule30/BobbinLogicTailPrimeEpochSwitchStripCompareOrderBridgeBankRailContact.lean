import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailPair

/-! Every pair of control and old target occurs at the same lag.
When the geometry is exact, each such contact carries the same
physical XOR mask along its entire flight. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (Agree ray)
open Trio (bit)

def inputs (x : Row) (i j u d : Nat) (q r sign : Bool) :=
  bit x i u=q ∧ bit x j (u+d)=r ∧ source x (u+d) j=(q ^^ sign)

structure Contact (x : Row) (i j u d : Nat) (q r sign : Bool) : Prop where
  values : inputs x i j u d q r sign
  zero : ray x (u+d) (↑j-1)=false
  line : mask (ray x u) i d=sign
  write : bit x j (u+d+1)=(r ^^ (q ^^ sign))
  isolated : through x i j u d r sign

variable {x : Row} {s i j p h u d : Nat} {q r sign : Bool}

theorem realize (a : Pair x s i j p h) (l : s≤u) (g : j=i+2*d+2)
    (b : inputs x i j u d q r sign) : Contact x i j u d q r sign := by
  have e := a.right (u+d) (by omega)
  obtain ⟨y,z⟩ := transfer g b.1 e.zero b.2.1 b.2.2
  have c := e.write
  rw [b.2.2] at c
  have f := b.2.1
  rw [bit] at f
  rw [f] at c
  exact ⟨b,e.zero,y,c,z⟩

theorem again (a : Pair x s i j p h) (l : s≤u)
    (b : inputs x i j u d q r sign) (k : Nat) :
    inputs x i j (u+(h+h)*k) d q r sign := by
  have v := a.order
  rw [inputs,show u+(h+h)*k+d=u+d+(h+h)*k by omega]
  have c := rightAt a (u:=u+d) (by omega) k
  exact ⟨(rightAt a l k _ (by omega)).trans b.1,(c _ (by omega)).trans b.2.1,
    (c _ (by omega)).trans b.2.2⟩

theorem receiver (a : Pair x s i j p h) (l : s≤u) (f : bit x i u=q)
    (b : source x (u+d) j=(q ^^ sign)) (r : Bool) :
    ∃v : Nat,(v=u ∨ v=u+h) ∧ Agree i (ray x v) (ray x u) ∧
      inputs x i j v d q r sign := by
  by_cases e : bit x j (u+d)=r
  · exact ⟨u,Or.inl rfl,fun _ _ => rfl,f,e,b⟩
  have y := leftAt a l
  have z := a.right (u+d) (by omega)
  refine ⟨u+h,Or.inr rfl,y,(y _ (by omega)).trans f,?_⟩
  rw [show u+h+d=u+d+h by omega]
  exact ⟨z.flip.trans ((show ∀c d : Bool,c≠d → (!c)=d by decide) _ _ e),
    (z.lower _ (by omega)).trans b⟩

theorem sender (a : Pair x s i j p h) (l : s≤u)
    (e : source x (u+d) j≠source x (u+d+p) j) (q : Bool) :
    let sign := bit x i u ^^ source x (u+d) j
    ∃v : Nat,(v=u ∨ v=u+p) ∧ Agree (↑i-1) (ray x v) (ray x u) ∧
      bit x i v=q ∧ source x (v+d) j=(q ^^ sign) := by
  by_cases f : bit x i u=q
  · refine ⟨u,Or.inl rfl,fun _ _ => rfl,f,?_⟩
    rw [f,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have b := a.left u l
  refine ⟨u+p,Or.inr rfl,b.lower,b.flip.trans
    ((show ∀c d : Bool,c≠d → (!c)=d by decide) _ _ f),?_⟩
  rw [show u+p+d=u+d+p by omega]
  exact (show ∀a b c d : Bool,a≠b → c≠d → d=(b ^^ (a ^^ c)) by decide) _ _ _ _ f e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
