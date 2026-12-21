import Rule30.Counter
import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! A write at an arbitrarily high tap of the growing left counter.
The western tape is the counter prefix up to, and excluding, the chosen
tap. The generated high supplies the missing bit. Both alternatives are
phases of one counter. At all later times they agree everywhere below the
address and complement one another at the address. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Address
open Rearm (West)

def phase (i s : Nat) (b : Bool) :=
  if Rule30.Counter.read s (Rule30.Counter.tap i)=b then s else s+2^i

def lowerTape (i s : Nat) : RingScan.Tape := fun k =>
  Carrier.ray Rule30.Counter.one s (↑(Rule30.Counter.tap i)-↑k-1)

def view (x : Row) (n i : Nat) : Row :=
  fun j => x (j-↑(n+Rule30.Counter.tap i:Nat))

def live (x : Row) (n i s : Nat) (b : Bool) :=
  Carrier.Agree (Rule30.Counter.tap i) (view x n i)
    (Carrier.ray Rule30.Counter.one (phase i s b))

variable {x y : Row} {n m i s : Nat} {b : Bool}

theorem set (h : Rule30.Counter.ready i≤s) (b : Bool) :
    Carrier.ray Rule30.Counter.one (phase i s b) (Rule30.Counter.tap i)=b := by
  rw [←Rule30.Counter.read_eq,phase]
  split
  · assumption
  next e =>
    rw [Rule30.Counter.flip i s h]
    cases t : Rule30.Counter.read s (Rule30.Counter.tap i) <;> cases b <;> simp_all

theorem below (h : Rule30.Counter.ready i≤s) (b : Bool) (t : Nat) :
    Carrier.Agree (↑(Rule30.Counter.tap i)-1)
      (Carrier.ray Rule30.Counter.one (phase i s b+t)) (Carrier.ray Rule30.Counter.one (s+t)) := by
  rw [phase]
  split
  · exact fun _ _ => rfl
  rw [show s+2^i+t=s+t+2^i by omega]
  exact (Rule30.Counter.clock i).prior.later (show Rule30.Counter.ready i≤s+t by omega)

theorem write (h : Rule30.Counter.ready i≤s) (w : West x (n+1)=lowerTape i s)
    (e : x (-↑n)=b) : live x n i s b := by
  intro j l
  rw [view]
  by_cases u : j=↑(Rule30.Counter.tap i)
  · rw [u,set h b,show ↑(Rule30.Counter.tap i)-↑(n+Rule30.Counter.tap i:Nat)=(-↑n:Int) by omega,e]
  have g := congrFun w (↑(Rule30.Counter.tap i)-j-1).toNat
  change x (-↑(n+1+(↑(Rule30.Counter.tap i)-j-1).toNat:Nat))=_ at g
  rw [lowerTape,show (-↑(n+1+(↑(Rule30.Counter.tap i)-j-1).toNat:Nat):Int)=
    j-↑(n+Rule30.Counter.tap i:Nat) by omega,
    show ↑(Rule30.Counter.tap i)-↑(↑(Rule30.Counter.tap i)-j-1).toNat-1=j by omega] at g
  exact g.trans (below h b 0 j (by omega)).symm

theorem live.read (a : live x n i s b) (t : Nat) :
    Carrier.Agree (Rule30.Counter.tap i)
      (Carrier.ray (view x n i) t) (Carrier.ray Rule30.Counter.one (phase i s b+t)) := by
  rw [Carrier.add Rule30.Counter.one]
  exact Carrier.Agree.after a t

theorem live.root (a : live x n i s b) : Clock.Root (view x n i) := by
  have g := Rule30.Counter.root.after (phase i s b)
  exact ⟨fun j l => (a _ (by omega)).trans (g.blank j l),(a _ (by omega)).trans g.high⟩

theorem live.grows (a : live x n i s b) {p : Nat} (h : 0<p) :
    ∃j, Clock.Tap (view x n i) p j := a.root.clocks h

theorem live.lower (a : live x n i s b) (h : Rule30.Counter.ready i≤s) (t : Nat) :
    Carrier.Agree (↑(Rule30.Counter.tap i)-1)
      (Carrier.ray (view x n i) t) (Carrier.ray Rule30.Counter.one (s+t)) :=
  fun j l => (a.read t j (by omega)).trans (below h b t j l)

theorem live.flips (a : live x n i s b) (h : Rule30.Counter.ready i≤s) (t : Nat) :
    Carrier.ray (view x n i) (t+2^i) (Rule30.Counter.tap i)=
      !Carrier.ray (view x n i) t (Rule30.Counter.tap i) := by
  have l : s≤phase i s b := by
    unfold phase
    split
    · exact Nat.le_refl _
    exact Nat.le_add_right _ _
  rw [a.read _ _ (Int.le_refl _),a.read _ _ (Int.le_refl _),←Nat.add_assoc]
  exact (Rule30.Counter.clock i).flip _ (show Rule30.Counter.ready i≤phase i s b+t by omega)

theorem opposite (a : live x n i s b) (c : live y m i s (!b))
    (h : Rule30.Counter.ready i≤s) (t : Nat) :
    Carrier.ray (view y m i) t (Rule30.Counter.tap i)=
      !Carrier.ray (view x n i) t (Rule30.Counter.tap i) := by
  have g := (Rule30.Counter.clock i).flip (s+t) (show Rule30.Counter.ready i≤s+t by omega)
  rw [a.read _ _ (Int.le_refl _),c.read _ _ (Int.le_refl _)]
  unfold phase
  by_cases z : Rule30.Counter.read s (Rule30.Counter.tap i)=b
  · rw [if_pos z,if_neg (by rw [z];simp),show s+2^i+t=s+t+2^i by omega,g]
  rw [if_neg z,if_pos (by cases b <;> simp_all),show s+2^i+t=s+t+2^i by omega,g,Bool.not_not]

end Address
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
