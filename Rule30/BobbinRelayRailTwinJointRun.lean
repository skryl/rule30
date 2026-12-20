import Rule30.BobbinRelayRailTwinJointFront
import Rule30.BobbinRelayRailTwinJointLow
import Rule30.BobbinRelayRailTwinJointHigh
import Rule30.BobbinRelayRailTwinSample

/-!
Read both independently controlled counts from a common program.
The front bit is seen directly after 1271 ticks.
The rear sample is on the same moving ray at an inverse-scan date.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option exponentiation.threshold 2000

theorem rear {x : Tape} {n : Nat} {b : Bool}
    (h : At x n (rearMark b)) (w : Window x n 1861 plate) :
    At x (n+1861) (Short.line (12+b.toNat)) := by
  cases b
  · exact Low.rear (i:=0) h w
  · exact High.rear (i:=0) h w

theorem result (a b : Bool) (s : Tape) :
    Ahead (reference a b s) 1917 (84+a.toNat) ∧
    At (reference a b s) 1917 (Short.line (12+b.toNat)) ∧
    drop (reference a b s) 1917=s := by
  obtain ⟨r,_,w,e⟩ := begin a b s
  exact ⟨forward a b s,rear r w,e⟩

def sample (a b : Bool) (s : Tape) (t : Nat) :=
  Rule30.run (row (source a b s)) (11+t) ((11+t:Int)-1916)

theorem natural (a b : Bool) (s : Tape) (t : Nat) :
    sample a b s t=atTime (reference a b s) t 1916 := by
  have e : sample a b s t=atTime (source a b s) (11+t) 1916 := by
    simp [sample,atTime,Cascade.frame]
  rw [e,run_eq,steps_add,run_eq]
  rfl

theorem probes (a b : Bool) (s : Tape) :
    sample a b s 1260=a ∧ sample a b s (date 1917 181)=(!b) ∧
    sample a b s (2^1917+1260)=a := by
  rw [natural,natural,natural]
  obtain ⟨f,r,_⟩ := result a b s
  have z := both (n:=1916) (r:=84) (s:=12) f r (by omega) (by omega) (by decide)
  cases a <;> cases b <;> exact z

theorem direct (a b : Bool) (s : Tape) :
    Rule30.run (row (source a b s)) 1271 (-645)=a := (probes a b s).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
