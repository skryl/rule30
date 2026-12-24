import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanLatch

/-! The newly computed latch bit drives the target. Ray 403
has path mask one. Its next cell at 405 has mask zero. Both
paths are direct for all eight inputs and all repetitions. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray)
open Rail (Contact)
set_option maxRecDepth 6800
set_option maxHeartbeats 900000

theorem align (k : Nat) : emit k+43731=arrival k ∧ emit k+1+43730=arrival k := by
  unfold emit visit start arrival
  omega

theorem firstHop (r s c : Bool) (k : Nat) :
    Trio.bit (row r s c) 405 (emit k+1)=pulse r s := by
  have g : ∀r s : Bool,(present 194 404 r s || present 194 405 r s)=true := by decide +kernel
  have f : (Trio.bit (row r s c) 404 (emit k) || Trio.bit (row r s c) 405 (emit k))=true := by
    rw [emit,small _ _ _ _ _ _ (by decide),small _ _ _ _ _ _ (by decide)]
    exact g r s
  have h := (steps r s c k).2.2
  unfold Trio.bit at f h ⊢
  rw [Carrier.advance,localRule,show (↑(405:Nat):Int)-1=↑(404:Nat) by decide,
    show (↑(405:Nat):Int)-2=↑(403:Nat) by decide,f,h,Bool.xor_true]
  rfl

theorem second (r s c : Bool) (k : Nat) :
    Contact (row r s c) 403 87867 (emit k) 43731 (r && !s) (prior c k) true ∧
    Contact (row r s c) 405 87867 (emit k+1) 43730 (pulse r s) (prior c k) false := by
  obtain ⟨p,g,b⟩ := receives r s c k
  constructor
  · apply evidence (by decide) (steps _ _ _ _).2.2
    · rw [(align k).1,Bool.xor_true]
      exact p
    · rw [(align k).1];exact g
    rw [(align k).1];exact b
  apply evidence (by decide) (firstHop _ _ _ _)
  · rw [(align k).2,Bool.xor_false];exact p
  · rw [(align k).2];exact g
  rw [(align k).2];exact b

theorem answer (r s c : Bool) (k : Nat) :
    Trio.bit (row r s c) 87867 (arrival k+1)=(prior c k ^^ pulse r s) := by
  have f := (second r s c k).2.write
  rwa [(align k).2,Bool.xor_false] at f

def encode (r s c : Bool) := row r (!s) (!c)

theorem exactGate (r s c : Bool) (k : Nat) :
    let x := encode r s c
    Contact x 32 400 (start k) 183 r (!s) false ∧
    Instruction x (visit k+1) ((!s) ^^ r) ∧ Instruction x (visit k+2) s ∧
    Instruction x (visit k+3) s ∧
    Contact x 403 87867 (emit k) 43731 (r && s) (prior (!c) k) true ∧
    Trio.bit x 87867 (arrival k+1)=(prior c k ^^ (r && s)) := by
  obtain ⟨_,a,b,d⟩ := instructions r (!s) (!c) k
  have y := (second r (!s) (!c) k).1
  have f := answer r (!s) (!c) k
  rw [Bool.not_not] at b d y
  rw [pulse,Bool.not_not,prior] at f
  refine ⟨flight _ _ _ _,a,b,d,y,?_⟩
  exact f.trans ((show ∀a b c : Bool,((!a) ^^ b ^^ (!c))=(a ^^ b ^^ c) by decide) _ _ _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
