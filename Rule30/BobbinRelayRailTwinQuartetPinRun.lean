import Rule30.BobbinRelayRailTwinQuartetPinAlgebra
import Rule30.BobbinRelayRailTwinQuartetPinLowA
import Rule30.BobbinRelayRailTwinQuartetPinLowB
import Rule30.BobbinRelayRailTwinQuartetPinLowC
import Rule30.BobbinRelayRailTwinQuartetPinLowD
import Rule30.BobbinRelayRailTwinQuartetPinHighA
import Rule30.BobbinRelayRailTwinQuartetPinHighB
import Rule30.BobbinRelayRailTwinQuartetPinHighC
import Rule30.BobbinRelayRailTwinQuartetPinHighD
import Rule30.BobbinRelayRailTwinQuartetPinBackA
import Rule30.BobbinRelayRailTwinQuartetPinBackB
import Rule30.BobbinRelayRailTwinQuartetPinBackC
import Rule30.BobbinRelayRailTwinQuartetPinBackD

/-! The two physical permutations on a single unmodified Rule 30 orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

theorem prefixOK (b : Bool) (j : Label) :
    (front b).Sends 10 (marks j) (delay (exchange b j)) (middle (exchange b j)) := by
  cases b <;> cases j
  · exact LowA.verified
  · exact LowB.verified
  · exact LowC.verified
  · exact LowD.verified
  · exact HighA.verified
  · exact HighB.verified
  · exact HighC.verified
  · exact HighD.verified

theorem suffixOK (j : Label) :
    back.Sends (delay j) (middle j) 10 (marks (next j)) := by
  cases j
  · exact BackA.verified
  · exact BackB.verified
  · exact BackC.verified
  · exact BackD.verified

variable {x : Tape} {f : Bits} {k n i : Nat} {j : Label}

theorem openSlot {s : Tape} {b : Bool} (h : AtLabel x n i j)
    (d : drop x n=(front b).slot (back.slot (load last s))) :
    AtLabel (steps x 1965) (n+2626) i (act b j) ∧
    drop (steps x 1965) (n+2626)=s := by
  obtain ⟨p,t⟩ := Card.transfer (i:=i) (prefixOK b j) (frontClock _) h d
  obtain ⟨q,r⟩ := Card.transfer (i:=i) (suffixOK _) backClock p t
  change AtLabel (steps (steps x 390) 1133) (n+512+1524) i (next (exchange b j)) at q
  have a := execute last q r
  have e (u : Label) : raise last u=0 := by cases u <;> rfl
  rw [via,e,Nat.add_zero i,←steps_add,←steps_add,Nat.add_assoc] at a
  exact a

theorem step (h : AtLabel x n i j) (d : drop x n=stock f k 0) :
    AtLabel (steps x 1965) (n+2626) i (act (f k) j) ∧
    drop (steps x 1965) (n+2626)=stock f (k+1) 0 :=
  openSlot h (d.trans (nextStock _ _))

theorem every (h : AtLabel x n i j) (d : drop x n=stock f 0 0) (k : Nat) :
    AtLabel (steps x (1965*k)) (n+2626*k) i (eval f j k) ∧
    drop (steps x (1965*k)) (n+2626*k)=stock f k 0 := by
  induction k with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,eval]
    exact step ih.1 ih.2

theorem actual (f : Bits) (a b : Bool) (k : Nat) :
    AtLabel (steps (seed f a b) (time k)) (atRay k) 0 (eval f (input a b) k) ∧
    drop (steps (seed f a b) (time k)) (atRay k)=stock f k 0 := by
  obtain ⟨p,t⟩ := Port.launch a b (stock f 0 0)
  rw [time,steps_add]
  exact every p t k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
