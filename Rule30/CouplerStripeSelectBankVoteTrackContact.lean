import Rule30.CouplerStripeSelectBankVoteTrackOrder
import Rule30.CouplerStripeSelectBankVoteTrackMeet

/-! The moving record accepts exactly the next
doubling. There is no need to know the doubling time. The
first successful contact determines the new visit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Next (x : Row) (u k : Nat) (a : Bool) (s : Nat) : Prop where
  after : u<s+k
  reached : Meets x k a (s+k)
  first : ∀t : Nat,u<t → t<s+k → ¬Meets x k a t

variable {x : Row} {u k m j n s t : Nat} {a b : Bool}

theorem determined (h : Next x u k a s) (g : Next x u k a t) : s=t := by
  by_cases l : s<t
  · exact False.elim (g.first _ h.after (by omega) h.reached)
  by_cases r : t<s
  · exact False.elim (h.first _ g.after (by omega) g.reached)
  omega

theorem begins (h : Pivot.Enabled x) : Next x 0 7 false (Rise.pulse 0) := by
  obtain ⟨j,b,y,g⟩ := Rise.atPulse h 0
  refine ⟨by omega,(passes h (atTime h 0) (by decide) g.scan).mpr ?_,?_⟩
  · have := Depth.nearSpot j b
    change Depth.spot j b< -14
    omega
  intro t _ l e
  obtain ⟨w,q,c⟩ := source e
  have v := first h c.1
  omega

theorem later (h : Rise.At m k a) (f : Rise.Patch x k n)
    (g : Depth.Gap (right x (Rise.pulse (m+1))) j b) :
    Depth.spot j b<Depth.spot k a := by
  have c := (Depth.prefixCycle h.2).double
  have e : Depth.period (m+4)*2=Rise.pulse (m+1) := by
    rw [Rise.twice,Nat.mul_two];rfl
  rw [e] at c
  have y := g.mark
  have z := g.size
  have p := Depth.nearSpot j b
  have q := Depth.nearSpot k a
  by_cases l : Depth.spot j b<Depth.spot k a
  · exact l
  rw [(Flow.outside f).after _ _ (by unfold Depth.slot;omega),c _ (by omega),
    Depth.origin _ _ (by omega)] at y
  contradiction

theorem contactAt (h : Rise.At m k a) (f : Rise.Patch x k n) :
    Next x (Rise.pulse m+k) k a (Rise.pulse (m+1)) := by
  have r := Rise.input h.1 f
  have l : 0<k := by have := h.1;omega
  obtain ⟨j,b,_,g⟩ := Rise.atPulse r (m+1)
  refine ⟨by rw [Rise.twice];have := positive m;omega,
    (passes r (atTime r _) l g.scan).mpr (later h f g.scan.address),?_⟩
  intro t _ u v
  obtain ⟨s,d,c⟩ := source v
  obtain ⟨j',b',_,z⟩ := issue r c.1
  rw [d,passes r c.1 l z.scan] at v
  have := bounded h f c.1 (by omega) z.scan.address
  omega

end Rule30.WriteChain.Select.Bank.Vote.Track
