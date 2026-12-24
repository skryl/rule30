import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanNear

/-! Whether the first two operands select the stored answer
can be detected on the flight itself. The two runs varying Z
have a common path mask precisely on the sensitive choices. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)
open Rail (Contact)

def beginAt (n t : Nat) := t-distance n

def waitAt (n t : Nat) := near (side n) (beginAt n t)

def indexAt (n t : Nat) := emitter (side n) (waitAt n t)

def sent (n t : Nat) (a b z : Bool) := signal (side n) (beginAt n t) a b z

def mask (n t : Nat) (a b z : Bool) :=
  Rail.mask (ray (Packed.encode a b z) (beginAt n t+waitAt n t))
    (indexAt n t) (distance n-waitAt n t)

def transfer (n t : Nat) (a b z : Bool) :=
  let x := Packed.encode a b z
  Contact x (indexAt n t) (destination n) (beginAt n t+waitAt n t) (distance n-waitAt n t)
    (sent n t a b z) (Trio.bit x (destination n) t)
    (sent n t a b z ^^ control n t a b z)

theorem flight (n t : Nat) (l : fromTime n 0≤t) (a b z : Bool) : transfer n t a b z := by
  have h : waitAt n t≤3 := nearby _ _
  obtain ⟨g,p⟩ := geometry n
  unfold fromTime at l
  have y : destination n=indexAt n t+2*(distance n-waitAt n t)+2 := by
    unfold indexAt
    unfold emitter at g ⊢
    omega
  have d : beginAt n t+waitAt n t+(distance n-waitAt n t)=t := by unfold beginAt;omega
  apply Packed.evidence y
  · rfl
  · rw [d,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    rfl
  · rw [d]
    exact (active n t (by omega) a b z).zero
  rw [d]

theorem line (n t : Nat) (l : fromTime n 0≤t) (a b z : Bool) :
    mask n t a b z=(sent n t a b z ^^ control n t a b z) :=
  (flight n t l a b z).line

theorem sameMask (n t : Nat) (l : fromTime n 0≤t) (a b : Bool) :
    mask n t a b false=mask n t a b true ↔ sensitivity (control n t) a b=true := by
  have d : sent n t a b false≠sent n t a b true :=
    distinct (side n) (beginAt n t) (by unfold fromTime at l;unfold beginAt;omega) _ _
  rw [line n t l,line n t l,sensitivity]
  exact (show ∀p q r s : Bool,p≠q → ((p ^^ r)=(q ^^ s) ↔ (r ^^ s)=true)
    by decide) _ _ _ _ d

theorem controls (n t k : Nat) (a b : Bool) : ∃v : Bool,∀z : Bool,
    control n t a b z=(v ^^ (sensitivity (control n t) a b && answer a b z k)) := by
  let f := control n t a b
  refine ⟨f false ^^ ((f false ^^ f true) && answer a b false k),?_⟩
  intro z
  change f z=(_ ^^ ((f false ^^ f true) && answer a b z k))
  cases z
  · rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rw [computed,computed,Packed.prior,Packed.prior]
  exact (show ∀u v a b : Bool,
    v=(u ^^ ((u ^^ v) && (false ^^ a ^^ b)) ^^ ((u ^^ v) && (true ^^ a ^^ b)))
    by decide) _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
