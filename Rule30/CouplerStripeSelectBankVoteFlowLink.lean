import Rule30.CouplerStripeSelectBankVoteFlowLive
import Rule30.CouplerStripeSelectBankVoteFlowEncode

/-! The initial source of the unbounded chain is exactly the
corrected payload on the moving slot, on the very tick of the write. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def begin (s k : Nat) (a : Bool) := s+Depth.finish k a

structure Link (x : Row) (s k : Nat) (p a : Bool) : Prop where
  scan : Depth.Scan (right x s) p k a
  reply : output x 31 (Depth.slot k) (begin s k a) 0=(Depth.data (right x s) k ^^ p)
  chain : Live x (Depth.slot k) (begin s k a)

variable {x : Row} {s k m : Nat} {p a b : Bool}

theorem negative (k : Nat) : Depth.slot k<0 := by unfold Depth.slot;omega

theorem initial (x : Row) (s k : Nat) (a : Bool) :
    output x 31 (Depth.slot k) (begin s k a) 0=Depth.data (Depth.done (right x s) k a) k := by
  rw [output,date,site,Int.natCast_zero,Int.sub_zero,begin,Switch.Register.add]
  rfl

theorem starts (s : Nat) (l : 0<s) (m : Depth.Launch (right (Depth.base true) s)) :
    ∃n k a,s=4096*(n+1) ∧ k≤s ∧ Link (Depth.base true) s k (Depth.returned true n) a := by
  obtain ⟨n,k,a,u,v,g,_,w⟩ := Depth.allStarts s l m
  exact ⟨n,k,a,u,v,g,(initial ..).trans w,free true _ (negative k) _⟩

theorem fromSeries (h : Depth.Repeated x p m k a b) (n : Nat)
    (v : Live x (Depth.slot k) (begin (Depth.date m n) k a)) :
    Link x (Depth.date m n) k p a :=
  ⟨h.scans.scan n,(initial ..).trans (h.written n),v⟩

def Returns (x : Row) (p : Bool) (m k : Nat) (a b : Bool) :=
  Depth.Repeated x p m k a b ∧ ∀n : Nat,Link x (Depth.date m n) k p a

theorem returns {u : Nat} (h : Depth.Repeated x p m k a b)
    (g : Patch x (Depth.base p) (Depth.slot k) u) : Returns x p m k a b :=
  ⟨h,fun n => fromSeries h n (patchLive (negative k) g _)⟩

theorem many (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ Returns (Depth.base p) p m k a b ∧
      ∀(x : Row) (u : Nat),Patch x (Depth.base p) (Depth.slot k) u → Returns x p m k a b := by
  obtain ⟨m,k,a,b,l,h,g⟩ := Depth.writes p r
  exact ⟨m,k,a,b,l,⟨h,fun n => fromSeries h n (free p _ (negative k) _)⟩,
    fun _ _ v => returns (g _ (outside v)) v⟩

end Rule30.WriteChain.Select.Bank.Vote.Flow
