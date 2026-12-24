import Rule30.CouplerStripeSelectBankVoteEastBitRound

/-! The literal western keys and the eastern bit are
independent. At any prescribed round their eight assignments
supply a NAND with an independently chosen target. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def input (b k z : Bool) : Row := fun i =>
  if i= -18 then k else if i= -19 then z else row b i

theorem literals (b k z : Bool) :
    input b k z 33=b ∧ input b k z (-18)=k ∧ input b k z (-19)=z ∧
      (∀i : Int,i≠ -18 → i≠ -19 → input b k z i=row b i) := by
  refine ⟨literal b,rfl,rfl,?_⟩
  intro i a u
  rw [input,if_neg a,if_neg u]

theorem held (b k z : Bool) : State (input b k z) b :=
  fun _ l => (literals b k z).2.2.2 _ (by omega) (by omega)

theorem installed (b k z : Bool) : ∃i,Flow.Edge (input b k z) i := by
  have f : Patch (row b) (input b k z) 8 3 := by
    intro i l
    unfold Flow.site Depth.slot at l
    exact (literals b k z).2.2.2 i (by omega) (by omega)
  exact patchEdge (seed b) f

theorem literalGate (b k z : Bool) :
    let x := input b k z
    ∃r c,Pair x b 0 r c ∧ Rise.second x date 8 true=(b ^^ k) ∧
      right x (date+date) (-19)=(z ^^ b) ∧
      right x (date+date+1) (-19)=(z ^^ b ^^ nand b k) := by
  obtain ⟨r,c,p⟩ := pair (held b k z) (installed b k z) 0
  have e : key (input b k z) b 0=k := by rw [key,base];rfl
  have u : data (input b k z) b 0=z := by rw [data,base];rfl
  refine ⟨r,c,p,?_,?_,?_⟩
  · simpa only [e,start,before,Nat.mul_zero,Nat.zero_add] using p.source.xor
  · simpa only [u,ask,before,Nat.mul_zero,Nat.zero_add] using p.received.target
  simpa only [e,u,ask,before,Nat.mul_zero,Nat.zero_add] using p.received.write

theorem truth (n : Nat) (b k z : Bool) :
    ∃u v r c,let x := input b u v
    Pair x b n r c ∧ key x b n=k ∧ right x (ask b n) (-19)=z ∧
      Rise.second x (start b n) 8 true=(b ^^ k) ∧
      right x (ask b n+1) (-19)=(z ^^ nand b k) := by
  let u := Depth.bit k n
  let v := z ^^ b ^^ (b && Depth.odd n)
  have h := held b u v
  obtain ⟨r,c,p⟩ := pair h (installed b u v) n
  obtain ⟨e,f⟩ := memory h n
  rw [(literals b u v).2.1] at e
  rw [(literals b u v).2.2.1] at f
  have same : ∀a d : Bool,(a ^^ d ^^ d)=a := by decide
  rw [Depth.bit,show u=Depth.bit k n by rfl,Depth.bit,same] at e
  rw [show v=(z ^^ b ^^ (b && Depth.odd n)) by rfl,same] at f
  change key (input b u v) b n=k at e
  change data (input b u v) b n=(z ^^ b) at f
  refine ⟨u,v,r,c,p,e,?_,?_,?_⟩
  · rw [p.received.target,f,same]
  · rw [p.source.xor,e]
  rw [p.received.write,e,f,same]

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
