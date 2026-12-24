import Rule30.CouplerStripeSelectBankRelayContact
import Rule30.CouplerStripeSelectBankRelayTimes
import Rule30.CouplerStripeSelectBankRelaySync

/-! A trigger and two successive returns. At both receivers
the first subsequent 01 event emits exactly the tap result obtained
from that pulse. No other 01 occurs in either waiting interval. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Rule30.WriteChain.Bank.ClockLoad (digits)

structure Route (x : Row) (t : Nat) (a b c : Bool) : Prop where
  trigger : feed x t 30=true
  inputs : digits (ray x (t+1))=(a,b,c)
  early : Contact x 30 118 (t+1) 43 a (!b)
  middle : Emits x 118 (t+44) (t+first a) (carry a b)
  late : Contact x 118 214124 (t+first a) 107002 (carry a b) (old a b c)
  final : Emits x 214124 (t+receive a) (t+second a b) (answer a b c)

variable {x : Row} {s i h t n w : Nat} {q a b c : Bool}

theorem emits (g : Source x s i h) (l : s≤t)
    (e : 1≤w) (f : w≤n)
    (r : mode x i (t+(w-1))=true)
    (z : ∀d : Fin n,d.val+1<w → mode x i (t+d.val)=false)
    (v : ray x (t+w) i=q) : Emits x i t (t+w) q := by
  have y := marker.mp r
  rw [show t+(w-1)+1=t+w by omega] at y
  refine ⟨by omega,fire g (by omega) y v,?_⟩
  intro u h k d
  have e := z ⟨u-t-1,by omega⟩ (by dsimp only;omega)
  dsimp only at e
  have r : flag x i (t+(u-t-1)+1) := by rwa [show t+(u-t-1)+1=u by omega]
  exact Bool.false_ne_true (e.symm.trans (marker.mpr r))

theorem contactAt {j d f k : Nat} {r : Bool} (g : Source x s j h) (l : s≤t)
    (a : Fire x i (t+f) q) (y : f+d=k)
    (e : ray x (t+k) j=r) (b : (ray x (t+k) j ^^ ray x (t+(k+1)) j)=q)
    (p : mode x j (t+k)=false) (c : j=i+2*d+2) (w : 2≤d) :
    Contact x i j (t+f) d q r := by
  refine contact (d:=d) g (by omega) a ?_ ?_ ?_ c w
  · rwa [Nat.add_assoc,y]
  · rw [Nat.add_assoc,y,toggled g (by omega),Nat.add_assoc t]
    exact b
  rwa [Nat.add_assoc,y]

theorem route (g : Board x s) (l : s≤t) (e : Profile (fun n => frame x (t+n)) a b c) :
    Route x t a b c := by
  dsimp only [Profile,frame,digits] at e
  obtain ⟨k,m,v,r,y,p,f,z,j,d,u,n,w,h,i⟩ := e
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bounds a b
  have a₀ : Fire x 30 (t+1) a := fire (j:=30) (t:=t+1) g.low (by omega) ((marker (j:=30) (u:=t)).mp m) (congrArg Prod.fst v)
  have a₁ : Emits x 118 (t+44) (t+first a) (carry a b) := by
    rw [first,←Nat.add_assoc]
    refine emits (i:=118) (t:=t+44) g.mid (by omega) (by omega) b₂ ?_ ?_ ?_
    · rw [show t+44+(waitOne a-1)=t+(first a-1) by unfold first;omega]
      exact f
    · intro q e
      rw [Nat.add_assoc]
      exact z q e
    rw [Nat.add_assoc]
    exact j
  have a₂ : Emits x 214124 (t+receive a) (t+second a b) (answer a b c) := by
    rw [second,←Nat.add_assoc]
    refine emits (i:=214124) (t:=t+receive a) g.top (by omega) (by omega) b₄ ?_ ?_ ?_
    · rw [show t+receive a+(waitTwo a b-1)=t+(second a b-1) by unfold second;omega]
      exact w
    · intro q e
      rw [Nat.add_assoc]
      exact h q e
    rw [Nat.add_assoc]
    exact i
  refine ⟨?_,v,?_,a₁,?_,a₂⟩
  · rw [toggled (j:=30) g.low l]
    exact k
  · refine contactAt (i:=30) (j:=118) (f:=1) (d:=43) (k:=44) (q:=a) (r:=!b)
      g.mid l a₀ rfl ?_ ?_ p (by decide) (by decide)
    · rw [show (↑(118:Nat):Int)=118 by rfl]
      exact r
    rw [show (↑(118:Nat):Int)=118 by rfl,show 44+1=45 by rfl]
    exact y
  refine contactAt (i:=118) (j:=214124) (f:=first a) (d:=107002) (k:=receive a)
    (q:=carry a b) (r:=old a b c) g.top l a₁.2.1 rfl ?_ ?_ n (by decide) (by decide)
  · rw [show (↑(214124:Nat):Int)=214124 by rfl]
    exact d
  rw [show (↑(214124:Nat):Int)=214124 by rfl]
  exact u

end Rule30.WriteChain.Select.Bank.Relay
