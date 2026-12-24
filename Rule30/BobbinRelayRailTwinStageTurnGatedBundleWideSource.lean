import Rule30.BobbinRelayRailTwinStageTurnGatedBundleSource
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWide

/-!
Prepare a third 3,493-ray record. The resulting tape also satisfies
the ordinary two-ended arithmetic interface.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Reread

structure Ready (x : Tape) (n i j : Nat) (a : Bool) (s : Tape) : Prop
    extends Input x n i j a s where
  spare : At (steps x 28) n (train pulse wide j)

def source (a b : Bool) (k m : Nat) := steps
  (Turn.initial a b k (Turn.supply m
    (Turn.supply 3 (Rec.concat Double.stem.testBit 130 (fun _ => false))))) 13

def depthAt (k m : Nat) := last k m+1+10479
def tape (a b : Bool) (k m r : Nat) (s : Tape) :=
  Double.prepare (source a b k m) (depthAt k m) (r+90) s

variable {x s : Tape} {n i j k m r : Nat} {a b : Bool}

theorem prepared (a b : Bool) (k m r : Nat) (l : r≤Turn.back b k m) (s : Tape) :
    Ready (tape a b k m r s) (depthAt k m) (Turn.front a k m+r+(3*Turn.speed a+90))
      (Turn.back b k m-r) a s := by
  obtain ⟨p,d⟩ := Turn.execute a b k m
    (Turn.supply 3 (Rec.concat Double.stem.testBit 130 (fun _ => false)))
  unfold Turn.Result at p
  obtain ⟨u,d⟩ := Stage.unpack d
  obtain ⟨v,d⟩ := Stage.unpack d
  obtain ⟨w,d⟩ := Stage.unpack d
  have t := (Stage.unpack d).1
  have q := Turn.next (by unfold last;omega) p u
  have g := Turn.next (by unfold last;omega) q v
  have c := Turn.next (by unfold last;omega) g w
  have e := extended (primed q.backward v) w
  have z := widened (extended (primed p.backward u) v) w
  have h : r+90≤Turn.back b k m+30+30+30 := by omega
  have y := Double.prepared (by unfold last;omega) c h t s
  have z' := rewind z h s
  have u' := rewind e h s
  rw [show Turn.front a k m+r+(3*Turn.speed a+90)=
        Turn.front a k m+Turn.speed a+Turn.speed a+Turn.speed a+(r+90) by omega,
      show Turn.back b k m-r=Turn.back b k m+30+30+30-(r+90) by omega]
  exact ⟨⟨y,u'⟩,z'⟩

def bias (N : Nat) := Double.Exact.bias N+567
def sizeAt (N i j : Nat) := depthAt (Double.Exact.pre i j) (Double.Exact.post N i j)
def exactTape (N i j : Nat) (s : Tape) := tape false true
  (Double.Exact.pre i j) (Double.Exact.post N i j) (Double.Exact.phase N i j) s

theorem square {N : Nat} (u : i≤N) (v : j≤N) (s : Tape) :
    Ready (exactTape N i j s) (sizeAt N i j) (bias N+i) j false s := by
  have e : Turn.front false (Double.Exact.pre i j) (Double.Exact.post N i j)+
      Double.Exact.phase N i j+(3*Turn.speed false+90)=bias N+i := by
    simp [Turn.front,Turn.speed,bias,Double.Exact.pre,Double.Exact.post,
      Double.Exact.phase,Double.Exact.bias]
    omega
  have q : Turn.back true (Double.Exact.pre i j) (Double.Exact.post N i j)=
      Double.Exact.phase N i j+j := by
    simp [Turn.back,Stage.rate,Double.Exact.pre,Double.Exact.post,Double.Exact.phase]
    omega
  have h := prepared false true (Double.Exact.pre i j) (Double.Exact.post N i j)
    (Double.Exact.phase N i j) (by rw [q];omega) s
  rw [e,q,Nat.add_sub_cancel_left] at h
  exact h

end Reread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
