import Rule30.CounterBranchRelaySplit
import Rule30.CounterBranchSite

/-! At any common higher rank, the two programs also produce recurrent differences at identical coordinates. They eventually reach every stationary pair. This compares histories and does not identify a halt in one history. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open CounterSpread (Split)
open Recurrent.Station (Differs)

variable {x y : Row} {j k : Int} {p : Nat}

theorem Response.sameSite (h : Response x y j k p) :
    ∃s : Nat,∀t≥s,∃w : Nat,t≤w ∧ w<t+2*p ∧ Split x y (min j k) w := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨u,e⟩ := a.ready
  obtain ⟨v,f⟩ := b.ready
  obtain ⟨i,l,w⟩ := c
  refine ⟨u+v+i+l,fun t r => ?_⟩
  have g : ∃m : Nat,m<2*p ∧ Split (ray x t) (ray y t) (min j k) m := by
    rcases Int.lt_trichotomy j k with d|d|d
    · rw [show min j k=j by omega]
      exact off (e _ (by omega)) (f _ (by omega)) d
    · subst k
      obtain ⟨m,le,z,_⟩ := w t (by omega) t (by omega)
      exact ⟨m,by omega,by rw [show min j j=j by omega];exact ⟨z.old,z.fresh⟩⟩
    rw [show min j k=k by omega]
    obtain ⟨m,le,z⟩ := off (f t (by omega)) (e t (by omega)) d
    exact ⟨m,le,z.1.symm,Ne.symm z.2⟩
  obtain ⟨m,le,c⟩ := g
  refine ⟨t+m,by omega,by omega,?_⟩
  rw [Split,Nat.add_assoc,Carrier.add x t,Carrier.add y t,Carrier.add x t,Carrier.add y t]
  exact c

theorem Response.station (h : Response x y j k p) (s : Int) : Differs x y s := by
  obtain ⟨m,e⟩ := h.sameSite
  intro T
  obtain ⟨w,l,_,z⟩ := e (m+T+(min j k-s).toNat) (by omega)
  obtain ⟨t,_,v⟩ := announce z s (by omega)
  exact ⟨_,by omega,v⟩

theorem stationary (q r s a b c : Bool) (d : upper (q && r) s≠upper (a && b) c) (u : Int) :
    Differs (input q r s) (input a b c) u := by
  obtain ⟨_,_,_,_,h⟩ := branches q r s a b c d 0
  exact h.station u

end Rule30.CounterBranch.Relay
