import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRun

/-! Trace both legs on the very same eight seeds. A 183-tick
transfer writes R into S by XOR. At a later common date the
register contains this result up to a fixed sign. The higher
register receives a two-control update from a nearby emitter. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Rail (Contact)

theorem first (n : Nat) (r s c : Bool) (k : Nat) :
    Trio.bit (load n r s c) 29 (start k)=r ∧
    Contact (load n r s c) 32 400 (depart k) 183 r s false ∧
    Trio.bit (load n r s c) 400 (visit k+1)=(s ^^ r) := by
  rw [load]
  split
  · exact launch _ _ _
  obtain ⟨y,z,d⟩ := launch r s (k+2^n)
  refine ⟨?_,?_,?_⟩
  · rw [Trio.bit,←Carrier.add,show width n+start k=start (k+2^n) by unfold width start;omega]
    exact y
  · apply delayed
    rw [show width n+depart k=depart (k+2^n) by unfold width depart start;omega]
    exact z
  rw [Trio.bit,←Carrier.add,show width n+(visit k+1)=visit (k+2^n)+1 by unfold width visit;omega]
  exact d

theorem both (n : Nat) :
    ∃f g a m : Bool,∃e : Nat,e<96 ∧ ∀r s c : Bool,
      Contact (load n r s c) 32 400 339 183 r s false ∧
      Trio.bit (load n r s c) 400 523=(s ^^ r) ∧
      Trio.bit (load n r s c) (site n) (arrive n)=c ∧
      ∀k : Nat,
        Gate (load n r s c) n (send n+width n*k) e
          (m ^^ Trio.bit (load n r s c) 400 523) (Trio.test f g a r s) := by
  obtain ⟨f,g,a,m,e,v,y⟩ := eight n
  refine ⟨f,g,a,m,e,v,?_⟩
  intro r s c
  have z : Trio.bit (load n r s c) 400 523=(s ^^ r) := (first n r s c 0).2.2
  refine ⟨(first n r s c 0).2.1,z,prepared n r s c,?_⟩
  rw [z,Bool.xor_comm s r]
  exact y r s c

def label (pole x : Bool) := if x then pole else !pole

theorem toffoli (n : Nat) :
    ∃f g a : Bool,∀p q z : Bool,
      let row := load n (label f p) (label g q) (z ^^ a)
      Trio.bit row (site n) (arrive n)=(z ^^ a) ∧
      Trio.bit row (site n) (arrive n+1)=(z ^^ (p && q)) := by
  obtain ⟨f,g,a,y⟩ := update n
  refine ⟨f,g,a,?_⟩
  intro p q z
  obtain ⟨c,d,_⟩ := y (label f p) (label g q) (z ^^ a)
  exact ⟨c,d.trans ((show ∀p q z f g a : Bool,
    (z ^^ a ^^ Trio.test f g a (label f p) (label g q))=(z ^^ (p && q))
    by decide +kernel) _ _ _ _ _ _)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
