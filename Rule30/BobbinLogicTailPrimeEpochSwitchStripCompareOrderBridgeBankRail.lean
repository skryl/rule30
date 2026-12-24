import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOrbit

/-! Along the other characteristic a bit advances two ray indices
per tick, or one physical site. Its XOR mask depends only on the
strictly eastern suffix of the launch row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (ray)
open Trio (bit)

def east (x y : Row) (i : Nat) := ∀j : Int,↑i<j → x j=y j

def travel (i d : Nat) : Int := ↑i+2*↑d

def mask (x : Row) (i : Nat) : Nat → Bool
  | 0 => false
  | d+1 => mask x i d ^^ (ray x d (travel i d+1) || ray x d (travel i d+2))

theorem path (x : Row) (i d : Nat) : ray x d (travel i d)=(x i ^^ mask x i d) := by
  induction d with
  | zero => simp [ray,Rule30.run,travel,mask]
  | succ d ih =>
    rw [Carrier.advance,show travel i (d+1)-2=travel i d by unfold travel;omega,
      show travel i (d+1)-1=travel i d+1 by unfold travel;omega,
      show travel i (d+1)=travel i d+2 by unfold travel;omega,ih,localRule,Bool.xor_assoc,mask]

theorem shadow {x y : Row} {i : Nat} (a : east x y i) (d : Nat)
    (j : Int) (l : travel i d<j) : ray x d j=ray y d j := by
  induction d generalizing j with
  | zero =>
    have f := a j (by unfold travel at l;omega)
    simpa [ray,Rule30.run] using f
  | succ d ih =>
    have z : travel i d+2<j := by unfold travel at *;omega
    rw [Carrier.advance,Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem unchanged {x y : Row} {i : Nat} (a : east x y i) (d : Nat) :
    mask x i d=mask y i d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mask,mask,ih,shadow a d _ (by omega),shadow a d _ (by omega)]

def through (x : Row) (i j u d : Nat) (old sign : Bool) :=
  ∀y : Row,east y (ray x u) i →
    ray y d (↑j-2)=(y i ^^ sign) ∧ ray y d (↑j-1)=false ∧ ray y d j=old ∧
    ray y (d+1) j=(old ^^ (y i ^^ sign))

theorem transfer {x : Row} {i j u d : Nat} {q r sign : Bool}
    (l : j=i+2*d+2) (a : bit x i u=q)
    (g : ray x (u+d) (↑j-1)=false) (b : bit x j (u+d)=r)
    (c : source x (u+d) j=(q ^^ sign)) :
    mask (ray x u) i d=sign ∧ through x i j u d r sign := by
  have z : (↑j:Int)-2=travel i d := by unfold travel;omega
  rw [source,Carrier.add,z,path] at c
  have e : mask (ray x u) i d=sign := by
    rw [bit] at a
    rw [a] at c
    exact Bool.xor_right_inj.mp c
  refine ⟨e,?_⟩
  intro y h
  have f : ray y d (↑j-2)=(y i ^^ sign) := by
    rw [z,path,unchanged h,e]
  have m : ray y d (↑j-1)=false := by rw [shadow h d _ (by omega),←Carrier.add,g]
  have t : ray y d j=r := by rw [shadow h d _ (by omega),←Carrier.add];exact b
  refine ⟨f,m,t,?_⟩
  rw [Carrier.advance,f,m,t,localRule,Bool.false_or,Bool.xor_comm]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
