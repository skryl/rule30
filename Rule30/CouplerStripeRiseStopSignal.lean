import Rule30.CouplerStripeRiseStopGap
import Rule30.CouplerStripeSelectBankVoteTrackPath

/-! One existing live flag, the two physical bits at its
position, and the orientation bit carried by the record token
recognize an exact tie. The flag need not report its age. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def touch (x : Row) (t : Nat) (i : Int) (a : Bool) :=
  let w := i-↑a.toNat
  Track.Flag x t w ∧ ¬Track.Both x t w ∧ Rule30.run x t (w+1)=(!a)

def Tie (x : Row) (k : Nat) (a : Bool) (t : Nat) :=
  touch x t (Track.post k a t) a

variable {x : Row} {s t k j : Nat} {a b : Bool}

theorem tieFrom (h : Tie x k a t) : ∃s,t=s+k ∧ Track.Live x s k := by
  obtain ⟨s,u,r,w,g⟩ := Track.fromFlag h.1
  unfold Track.post Depth.spot at w
  have z : u=k := by omega
  subst u
  exact ⟨s,r,g⟩

theorem tieAt (x : Row) (s k : Nat) (a : Bool) :
    Tie x k a (s+k) ↔ Track.Live x s k ∧ Depth.waiting (right x s) k≠true ∧
      Carrier.ray (right x s) k 1=(!a) := by
  have e : Track.post k a (s+k)-↑a.toNat=↑s-↑k := by unfold Track.post spot;omega
  have f : Track.Flag x (s+k) (↑s-↑k) ↔ Track.Live x s k := by
    constructor
    · intro u
      obtain ⟨v,w,j,h,y⟩ := Track.fromFlag u
      have g : v=s := by omega
      have l : w=k := by omega
      subst v
      subst w
      exact y
    exact Track.toFlag
  unfold Tie touch
  dsimp only
  rw [e,Track.pair,f,Depth.physical,show (↑s:Int)+1-↑k=↑s-↑k+1 by omega]

theorem detects (p : Pivot.Enabled x) (c : Track.Clock x s) (l : 0<k)
    (g : Depth.Scan (right x s) true j b) :
    Tie x k a (s+k) ↔ spot j b=spot k a := by
  rw [tieAt,Track.alive p c g]
  have y := Depth.nearSpot j b
  have z := Depth.nearSpot k a
  by_cases d : k<j
  · exact iff_of_false (fun v => v.2.1 (g.early _ l d)) (by omega)
  by_cases e : j<k
  · exact iff_of_false (fun v => by have := v.1;omega) (by omega)
  have f : k=j := by omega
  subst k
  rw [g.stop,g.side]
  cases a <;> cases b <;> simp [spot] <;> omega

theorem tie (p : Pivot.Enabled x) (c : Track.Clock x s) (l : 0<k) :
    Tie x k a (s+k) ↔ Visit x s (spot k a) := by
  obtain ⟨j,b,v,g⟩ := Track.issue p c
  rw [detects p c l g.scan]
  exact ⟨fun e => ⟨j,b,v,g,e⟩,fun y => Visit.unique ⟨j,b,v,g,rfl⟩ y⟩

theorem strict (p : Pivot.Enabled x) (c : Track.Clock x s) (l : 0<k)
    {i : Int} (v : Visit x s i) :
    Track.Meets x k a (s+k) ↔ i<spot k a := by
  obtain ⟨j,b,_,g,rfl⟩ := v
  exact Track.passes p c l g.scan

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
