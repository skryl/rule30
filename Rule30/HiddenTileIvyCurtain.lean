import Rule30.HiddenTileIvyNeighbor

/-! The protected half-plane inherits the period of the
instructions even while site zero reports a new halt or a late
diagnostic change. No periodicity of the packet is required. -/
namespace Rule30.HiddenTile.Ivy
open Twig (Feed fill state)
open Fir (view)

def remaining (f : Feed) (n : Nat) : Feed := fun k => f (n+k)

variable {f : Feed} {r s : Nat → Row} {n m p t : Nat} {j : Int}

theorem remaining.supply (f : Feed) (n : Nat) :
    Ivy.supply (remaining f n) 0=Ivy.supply f n := by
  have e (u k : Nat) : build (remaining f n) k u=build f (n+k) u := by
    induction u generalizing k with
    | zero => rfl
    | succ u ih => rw [build,build,remaining,ih,Nat.add_assoc]
  funext j
  rw [Ivy.supply,Ivy.supply,e,Nat.add_zero]

theorem reference.ready (f : Feed) (n : Nat) :
    Ready (reference f (period*n)) (remaining f n) (state f 0 0 n) := by
  have q : machine (reference f (period*n))=orbit (fill (supply f 0) 0) n := by
    funext a
    rw [machine,view,reference,orbit,probe,show (-16856:Int)+(16856+a)=a by omega]
  rw [Ready,q,Aligned,remaining.supply]
  have h := (initial f 0 0).after n
  rwa [Nat.zero_add] at h

theorem reference.shift (f : Feed) (n t : Nat) (l : j<0) :
    reference f (period*n+t) j=reference (remaining f n) t j := by
  have q := (reference.ready f n).insulated.west t l
  change run (view (run (fill (supply f 0) 0) (period*n)) probe) t j=_ at q
  rw [Fir.view_run,←run_add,view] at q
  exact q

theorem Insulated.join {g : Feed} (a : Insulated r f) (b : Insulated s g)
    (e : ∀k,f (n+k)=g (m+k)) (t : Nat) (l : j<0) :
    r (period*n+t) j=s (period*m+t) j := by
  rw [a.west _ l,b.west _ l,reference.shift _ _ _ l,reference.shift _ m _ l]
  rw [show remaining f n=remaining g m from funext e]

theorem Insulated.periodic (a : Insulated r f) (q : Repeats f n p)
    (u : period*n≤t) (l : j<0) :
    r (t+period*p) j=r t j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [show period*n+v+period*p=period*(n+p)+v by rw [Nat.mul_add];omega]
  apply a.join a _ v l
  intro k
  rw [show n+p+k=n+k+p by omega,q.2 _ (by omega)]

end Rule30.HiddenTile.Ivy
