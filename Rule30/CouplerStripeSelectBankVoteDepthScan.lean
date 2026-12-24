import Rule30.CouplerStripeSelectBankVoteDepthWrite
import Rule30.CouplerStripeSelectBankVoteDepthFound
import Rule30.CouplerStripeSelectBankVoteDepthTag

/-! A moving pair identifies the first encounter after every
positive word match. All interactions are on the unaltered field. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

def waiting (x : Row) (t : Nat) := ray x t 0 && ray x t 1

structure Scan (x : Row) (p : Bool) (k : Nat) (a : Bool) : Prop where
  start : Launch x
  issue : Round x p true true
  address : Gap x k a
  early : ∀t : Nat,0<t → t<k → waiting x t=true
  stop : waiting x k=false
  side : ray x k 1=(!a)
  stored : ∀t : Nat,2≤t → t≤k → ray x t 3=bit p t
  fetched : ray x k (-1)=bit (data x k) k
  gated : a=true → data (right x (k+2)) k=interim x p k
  emitted : ray x (k+3) 5=result x p k a
  written : data (right x (k+3)) k=result x p k a

variable {p a : Bool} {k n : Nat}

theorem assemble {x : Row} (m : Launch x) (r : Round x p true true)
    (h : Pins x p) (g : Gap x k a) : Scan x p k a := by
  obtain ⟨y,z⟩ := hit h g
  refine ⟨m,r,g,?_,?_,z,
    fun t l u => (keep h g l u).keep,payload g,(write h g).1,(outputs h g).2,(write h g).2⟩
  · intro t l u
    obtain ⟨b,c⟩ := front h g u
    rw [waiting,b,c l]
    rfl
  rw [waiting,y,z]
  cases a <;> simp

theorem scan (g : Gap (epoch p n) k a) :
    Scan (epoch p n) (bit p n) k a :=
  assemble ((launches p (4096*n)).mpr (by omega)) (vote p n) (pins p n) g

def returned (p : Bool) (n : Nat) := ray (stage (base p) (2*n+1)) 15 31

theorem timed (p : Bool) (t : Nat) (l : 0<t) (m : Launch (right (base p) t)) :
    ∃n k a,t=4096*(n+1) ∧ k≤t ∧ Scan (right (base p) t) (returned p n) k a := by
  rw [launches] at m
  let n := t/4096-1
  have e : t=4096*(n+1) := by unfold n;omega
  obtain ⟨k,a,b,g⟩ := existsGap p (n+1) (by omega)
  refine ⟨n,k,a,e,by omega,?_⟩
  rw [e,returned,(previous p n).1]
  exact scan g

theorem timeUnique {x : Row} {u : Nat} {b v : Bool}
    (h : Scan x p k a) (g : Scan x v u b) : k=u ∧ a=b := by
  have f := h.address.size
  have m := g.address.size
  have e : k=u := by
    by_cases y : k<u
    · have := g.early k (by omega) y
      rw [h.stop] at this
      contradiction
    by_cases z : u<k
    · have := h.early u (by omega) z
      rw [g.stop] at this
      contradiction
    omega
  subst u
  have j := h.side.symm.trans g.side
  exact ⟨rfl,Bool.not_inj j⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
