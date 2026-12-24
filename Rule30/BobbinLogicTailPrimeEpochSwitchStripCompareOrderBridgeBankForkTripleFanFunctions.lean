import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanGrid

/-! The 16 truth words occur in either parity of the same
eastward light ray, at every sufficiently late departure.
These are actual evolving cells. The offsets describe where
to read, with no modifications to a cell or control input. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Phase.Arc (delay)

def encode (f : Bool → Bool → Bool) :=
  (f false false).toNat+2*(f true false).toNat+4*(f false true).toNat+8*(f true true).toNat

theorem allBits (f : Bool → Bool → Bool) :
    encode f<16 ∧ ∀r s : Bool,(encode f).testBit (index r s)=f r s := by
  have h : ∀a b c d : Bool,
      let w := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
      w<16 ∧ w.testBit 0=a ∧ w.testBit 1=b ∧ w.testBit 2=c ∧ w.testBit 3=d := by decide +kernel
  obtain ⟨l,g,t,u,z⟩ := h (f false false) (f true false) (f false true) (f true true)
  refine ⟨l,?_⟩
  intro r s
  cases r <;> cases s
  · exact g
  · exact u
  · exact t
  exact z

theorem readAt (v k j : Nat) (l : j≤591) (r s : Bool) :
    Trio.bit (layout r s) j (752+v+16*k)=present v j r s := by
  rw [Trio.bit,layout,Phase.Arc.atTime,show 752+v+16*k+delay 4 r s=752+v+delay 4 r s+16*k by omega,
    ((segment.later (show 752≤752+v+delay 4 r s by omega)).times k) _ (by omega),
    base,device,atRay]
  rfl

def find (b : Bool) (t : Nat) (f : Bool → Bool → Bool) :=
  offset b ((t-752)%16) (encode f)

theorem functions (b : Bool) (t : Nat) (l : 752≤t) (f : Bool → Bool → Bool) :
    let d := find b t f
    d<96 ∧ ∀r s : Bool,Trio.bit (layout r s) (track b+2*d) (t+d)=f r s := by
  obtain ⟨z,y⟩ := allBits f
  obtain ⟨v,x⟩ := checked b ⟨(t-752)%16,by omega⟩ ⟨encode f,z⟩
  have a : find b t f<96 := v
  refine ⟨a,?_⟩
  intro r s
  change Trio.bit (layout r s) (track b+2*find b t f) (t+find b t f)=f r s
  have c : track b≤401 := by cases b <;> decide
  have e := readAt ((t-752)%16+find b t f) ((t-752)/16) (track b+2*find b t f) (by omega) r s
  rw [show 752+((t-752)%16+find b t f)+16*((t-752)/16)=t+find b t f by omega] at e
  exact e.trans ((x r s).trans (y r s))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
