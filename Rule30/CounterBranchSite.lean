import Rule30.CounterBranchWrite
import Rule30.RecurrentStationControl

/-!
The comparison can be made at the same moving coordinate. A fresh
difference there necessarily causes a difference at a stationary
two-site port once the moving coordinate is far enough west.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake
open CounterSpread (Split gap)
open Recurrent.Station (port difference Differs)

variable {x y : Row} {j k : Int} {n p : Nat} {c d : Bool}

theorem off (a : Rail x p j) (b : Rail y p k) (l : j<k) :
    ∃ w : Nat, w<2*p ∧ Split x y j w := by
  have g (t : Nat) : gap x y j (t+p)=(!gap x y j t) := by
    rw [gap,gap,a.flip,b.before.repeat _ _ (by omega)]
    simp
  have u : ∃ s : Nat, s≤p ∧ gap x y j s=false := by
    cases e : gap x y j 0
    · exact ⟨0,by omega,e⟩
    exact ⟨0+p,by omega,by rw [g,e];rfl⟩
  obtain ⟨s,r,e⟩ := u
  obtain ⟨w,_,t,v⟩ := CounterSpread.rising (p:=p) e (by rw [g,e];rfl)
  exact ⟨w,by omega,(show ∀ a b c d : Bool, (a ^^ b)=false ∧ (c ^^ d)=true →
    a=b ∧ c≠d by decide) _ _ _ _ v⟩

theorem Routing.shared (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Rail x (delay n) j) (b : Rail y (delay n) k) :
    ∃ w : Nat, w<2*delay n ∧ Split x y (min j k) w := by
  rcases Int.lt_trichotomy j k with l|l|l
  · rw [show min j k=j by omega]
    exact off a b l
  · subst k
    have u := h.above (n:=n) (j:=j) ⟨0,by rw [start]; exact a⟩
    obtain ⟨w,t,v,_⟩ := h.writes g r a b u (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    exact ⟨w,by omega,by rw [show min j j=j by omega];exact ⟨v.old,v.fresh⟩⟩
  rw [show min j k=k by omega]
  obtain ⟨w,t,u,v⟩ := off b a l
  exact ⟨w,t,u.symm,Ne.symm v⟩

theorem Routing.sameSite (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Slot x (delay n) j) (b : Slot y (delay n) k) :
    ∃ u : Nat, ∀ t≥u, ∃ w : Nat, t≤w ∧ w<t+2*delay n ∧ Split x y (min j k) w := by
  obtain ⟨u,e⟩ := a.ready
  obtain ⟨v,f⟩ := b.ready
  refine ⟨max u v,fun t l => ?_⟩
  obtain ⟨w,m,z⟩ := (h.after t).shared (g.after t) r (e t (by omega)) (f t (by omega))
  refine ⟨t+w,by omega,by omega,?_⟩
  rw [Split, Nat.add_assoc,Carrier.add x t,Carrier.add y t,Carrier.add x t,Carrier.add y t]
  exact z

theorem announce (z : Split x y j n) (s : Int) (l : j-↑(n+1:Nat)≤s) :
    ∃ t : Nat, t≤(s-j+↑(n+1:Nat)).toNat ∧
      port (run x (n+1+t)) s ≠ port (run y (n+1+t)) s := by
  obtain ⟨t,b,f⟩ := difference (s:=s) z.2 l
  exact ⟨t,by omega,f⟩

theorem Routing.station (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Slot x (delay n) j) (b : Slot y (delay n) k) (s : Int) :
    Differs x y s := by
  obtain ⟨m,e⟩ := h.sameSite g r a b
  intro T
  obtain ⟨w,l,_,z⟩ := e (m+T+(min j k-s).toNat) (by omega)
  obtain ⟨t,_,v⟩ := announce z s (by omega)
  exact ⟨_,by omega,v⟩

end Rule30.CounterBranch
