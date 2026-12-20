import Rule30.TrackSpoolSpindleThreadShadow
import Rule30.TrackSpoolSpindleDuetPeriodic

/-!
A single fixed cold reference supplies the entire stock for infinite
Reel-to-Forward cycles. The cold ray is used only to construct the
common preimage. The active computation later runs on the same stock.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Rule30.Forward (Op)
open Plan.Packed (pack pack_bit pack_lt)
open StripPlan (Part)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5300

def stride (n : Nat) := space n []
def plate (u : Nat → Op) (n : Nat) : Part :=
  ⟨stride n,time n,pack (fun i => strip u n [] (stride n-1-i)) (stride n),
    by change 549+456*(n+1)+16≤2*(60+312*(n+2)+8);omega,pack_lt _ _⟩
def field (u : Nat → Op) (n : Nat) := StripPlan.Repeated.tile (plate u n)
def cold (u : Nat → Op) (n : Nat) (j : Int) : Row := fun r =>
  if r<j+549 then field u n (j+548-r).toNat else false

theorem stride_eq (n : Nat) : stride n=1021+456*n := by
  change 549+456*(n+1)+16=_
  omega

theorem positive (u : Nat → Op) (n : Nat) : 0<(plate u n).width := by
  change 0<stride n
  rw [stride_eq];omega

theorem periodic (u : Nat → Op) (n : Nat) :
    ∃m d,0<d ∧ m+d≤2^(2*time n) ∧ ∀i,field u n (m+i+d)=field u n (m+i) :=
  StripPlan.Repeated.periodic (plate u n)

theorem first (u : Nat → Op) (n i : Nat) (h : i<stride n) :
    field u n i=strip u n [] i := by
  rw [field,StripPlan.Repeated.early (positive u n) i h]
  change (pack (fun r => strip u n [] (stride n-1-r)) (stride n)).testBit (stride n-1-i)=_
  rw [pack_bit,decide_eq_true (by omega),Bool.true_and,show stride n-1-(stride n-1-i)=i by omega]

theorem coldField (u : Nat → Op) (n : Nat) (j : Int) (i : Nat) :
    cold u n j (j+548-↑i)=field u n i := by
  rw [cold,if_pos (by omega),show (j+548-(j+548-↑i)).toNat=i by omega]

theorem coldReady (u : Nat → Op) (n : Nat) (j : Int) :
    Ready (cold u n j) j u n [] := by
  intro i l
  rw [coldField,first u n i l]

theorem coldQuiet (u : Nat → Op) (n : Nat) (j : Int) : Quiet (cold u n j) j n :=
  (coldReady u n j).shadow (fun _ h => if_neg (by omega))

theorem coldCycle (u : Nat → Op) (n : Nat) (j : Int) (i : Nat) :
    frame (cold u n j) (time n) (endAt j n-1-↑i)=field u n i := by
  let p := plate u n
  have a : StripPlan.Ready (cold u n j) (j+549) (p::List.replicate (i+1) p) := by
    rw [←List.replicate_succ]
    intro r l
    rw [StripPlan.Repeated.stock (positive u n) _ _ l,
      show j+549-1-↑r=j+548-↑r by omega]
    exact coldField ..
  have g : StripPlan.Clear (cold u n j) (j+549) p := fun _ _ => if_neg (by omega)
  have e (k : Nat) : k≤StripPlan.width (List.replicate k p) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [List.replicate_succ,StripPlan.width]
      have r : 0<p.width := positive u n
      omega
  have t := a.again g i (e _)
  rw [StripPlan.Repeated.stock (positive u n) _ _ (e _),
    show j+549-↑p.width=endAt j n by
      change j+549-↑(stride n)=_;rw [stride_eq];unfold endAt cut;omega] at t
  exact t

end Rule30.TrackSpool.Spindle.Thread
