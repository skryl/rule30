import Rule30.CouplerStripeSelectBankVoteFlowLink

/-! All the finite tests below preserve the same recurrent
address on the initial patch. The bit just written is the source of
the next physical CNOT and also changes the following timing choice. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def launch (m k : Nat) (a : Bool) (n : Nat) := begin (Depth.date m n) k a

theorem one (p : Bool) (k : Nat) :
    Patch (Depth.load p k true) (Depth.base p) (Depth.slot k) 1 := by
  intro r e
  rw [Depth.load,if_neg (by unfold site at e;omega)]

theorem sensitive (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ Returns (Depth.base p) p m k a b ∧
      Returns (Depth.load p k true) p m k a b ∧
      ∀n : Nat,
        let x := Depth.base p
        let y := Depth.load p k true
        let i := Depth.slot k
        let t := launch m k a n
        output y 31 i t 0=(!output x 31 i t 0) ∧
        date y 31 i t 1=date x 31 i t 1 ∧
        (pause y 31 i t 1=0 ↔ pause x 31 i t 1≠0) := by
  obtain ⟨m,k,a,b,l,h,u⟩ := many p r
  refine ⟨m,k,a,b,l,h,u _ _ (one p k),?_⟩
  intro n
  have s : Shared (site (Depth.slot k) 0+1) (Depth.load p k true) (Depth.base p) := by
    simpa [site] using Depth.preserved p k true
  have e : Depth.load p k true (site (Depth.slot k) 0)=(!Depth.base p (site (Depth.slot k) 0)) := by
    rw [site,Int.natCast_zero,Int.sub_zero,Depth.load,if_pos rfl,Depth.origin _ _ (negative k)]
    rfl
  exact ⟨flipOutput s e _ _,equalDate s _ _ _ (by unfold site;omega),
    opposite (beacon p) (by have := negative k;omega) s e _⟩

theorem allInputs (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ ∀(n : Nat) (v w : Bool),∃x,
      Patch x (Depth.base p) (Depth.slot k) 2 ∧ Returns x p m k a b ∧
      let i := Depth.slot k
      let t := launch m k a n
      operand x 31 i t 0=v ∧ output x 31 i t 0=w ∧ output x 31 i t 1=(v ^^ w) ∧
      (pause x 31 i t 1=0 ↔ w=phase (Depth.base p) 31 i t 0) := by
  obtain ⟨m,k,a,b,l,_,u⟩ := many p r
  refine ⟨m,k,a,b,l,?_⟩
  intro n v w
  obtain ⟨x,q,z⟩ := trial (i:=Depth.slot k) (beacon p) (by have := negative k;omega)
    (launch m k a n) v w
  exact ⟨x,q,u _ _ q,z⟩

theorem words (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ ∀(n len : Nat) (w : Nat → Bool),
      let i := Depth.slot k
      let t := launch m k a n
      let y := encode (Depth.base p) 31 i t w len
      Patch y (Depth.base p) i len ∧ Returns y p m k a b ∧ Fits y 31 i t len w := by
  obtain ⟨m,k,a,b,l,_,u⟩ := many p r
  refine ⟨m,k,a,b,l,?_⟩
  intro n len w
  obtain ⟨q,z⟩ := compiled (i:=Depth.slot k) (beacon p) (by have := negative k;omega)
    (launch m k a n) len w
  exact ⟨q,u _ _ q,z⟩

end Rule30.WriteChain.Select.Bank.Vote.Flow
