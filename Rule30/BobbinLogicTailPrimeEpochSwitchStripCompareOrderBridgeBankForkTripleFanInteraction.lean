import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanParity

/-! For each still higher address, some common instant has
an odd truth table in the three independent phase bits. Thus
the sensitivity to the third operand is itself nonlinear in
the first two operands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)

def destination (n : Nat) := site (n+1)

def value (n t : Nat) := Trio.bit base (destination n) t

def control (n t : Nat) (a b z : Bool) := source (Packed.encode a b z) t (destination n)

def sensitivity (f : Bool → Bool → Bool → Bool) (a b : Bool) :=
  f a b false ^^ f a b true

def odd (f : Bool → Bool → Bool → Bool) :=
  (sensitivity f false true ^^ sensitivity f true true) ^^
    (sensitivity f false false ^^ sensitivity f true false)

theorem sourceAt (n t : Nat) (l : ready (n+1)≤t) (a b z : Bool) :
    control n t a b z=change (value n) (t+4*phase a b z) := by
  have y := ((pair (n+1)).right (t+4*phase a b z) (by omega)).write
  unfold control change value Trio.bit destination
  rw [same,source,←Carrier.add,Nat.add_comm (4*phase a b z),y,←Bool.xor_assoc,
    Bool.xor_self,Bool.false_xor]
  rfl

theorem parityAt (n t : Nat) (l : ready (n+1)≤t) :
    odd (control n t)=fold (change (value n)) t := by
  simp only [odd,sensitivity,sourceAt n t l]
  rfl

theorem alternative (f : Bool → Bool → Bool → Bool) (h : odd f=true) :
    ∃g p w : Bool,∀a b : Bool,sensitivity f a b=Trio.test g p w a b := by
  obtain ⟨g,p,w,a,c,d,e⟩ := (show ∀a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d))=true → ∃g p w : Bool,a=Trio.test g p w false true ∧
    b=Trio.test g p w true true ∧ c=Trio.test g p w false false ∧ d=Trio.test g p w true false
    by decide +kernel) _ _ _ _ h
  refine ⟨g,p,w,?_⟩
  intro i j
  cases i <;> cases j
  · exact d
  · exact a
  · exact e
  exact c

theorem period (n : Nat) : width (n+1)=32*2^n := by
  rw [width,Nat.pow_succ,Nat.mul_comm (2^n),←Nat.mul_assoc]

theorem existsGate (n u : Nat) (l : ready (n+1)≤u) :
    ∃t : Nat,u≤t ∧ t<u+width (n+1) ∧ odd (control n t)=true := by
  have e : value n (u+32*2^n)=(!value n u) := by
    rw [←period]
    exact ((pair (n+1)).right _ l).flip
  obtain ⟨k,v,p,d,g⟩ := somewhere (value n) u (2^n) e
  refine ⟨u+32*k+v,by omega,by rw [period];omega,?_⟩
  rw [parityAt n _ (by omega)]
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
