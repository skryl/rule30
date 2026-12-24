import Rule30.BobbinLogicDepthCarryEarly
import Rule30.BobbinLogicDepthCarryReplay

/-! One fixed 39-cell seed supplies arbitrarily deep generated writes and arbitrarily long chains of uses after a reset. Varying four initial bits instead realizes every gate input at a specified visit and for infinitely many subsequent visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- A depth chosen on the unmodified blank extension. For each word,
the later visits in the same residue class have exactly that word, too. -/
def Full (a b : Bool) (p d k : Nat) :=
  ∀r,Admits a b d r → ∀n u x y z,
    ∃w,Range.RangeOf r w d 4 ∧
      ∀j,
        let s := epoch w p (2*(n+16*j)+1)
        let t := turn a b p d
        Run a b p d k s ∧ Has s t d u x y z ∧
          recordBit s d=(u ^^ mask a b p d t) ∧
          firstAnswer s d=(x ^^ polarity a b p d) ∧
          Chain s t d k u x y z

theorem full {a b : Bool} {p d k : Nat} (g : Record (program a b) p d)
    (l : 4*k+1<d) : Full a b p d k := by
  intro r h n u x y z
  obtain ⟨w,v,f,_⟩ := assignments r p n (turn a b p d) d u x y z
  have m := Range.allowed h v
  refine ⟨w,v,fun j => ?_⟩
  have b := again (replay g m n j) f
  have e := inputs g m b
  exact ⟨execute g m _ l,b,e.1,e.2,repeated k (room g m _ l) b⟩

theorem physical (z : Row) (p n t d : Nat) :
    cell (epoch z p n) t d=Rule30.run z (p*n+t) (↑(p*n+t:Nat)+atDepth d) := by
  rw [cell,epoch,Bridge.add,Bridge.site]

theorem unbounded (a b : Bool) (limit k : Nat) :
    let z := program a b
    ∃p d : Nat,limit<d ∧ 4*k+1<d ∧ Record z p d ∧
      lag d+1<p ∧ (turn a b p d=p ∨ turn a b p d=p+1) ∧
      turn a b p d+2*k<2*p ∧
      (∀n,Run a b p d k (epoch z p (2*n+1))) ∧ Full a b p d k := by
  obtain ⟨p,d,l,u,v,r,f⟩ := original a b (limit+6) k
  have t := soon a b p d
  have h := earlierThan r (by omega)
  exact ⟨p,d,by omega,u,r,h,t,by unfold lag at h;omega,f,full r u⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
