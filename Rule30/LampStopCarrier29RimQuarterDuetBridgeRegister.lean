import Rule30.LampStopCarrier29RimQuarterDuetBridgeStored

/-! Lower taps store an arbitrary finite word. The next tap is
filled by the incoming bit. The initial vector and every subsequent
counter step are raw readings of the same orbit. Every vector occurs
once in each full cycle. -/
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

namespace Adjust.Quarter.Duet.Bridge.Address
open Rule30.Counter (tap ready start dial read snapshot)

def seedTime (u : List Bool) := Rule30.Counter.ready u.length+dial (Rule30.Counter.ready u.length) u u.length

def record (x : Row) (n i t : Nat) :=
  List.ofFn fun k : Fin (i+1) => Carrier.ray (view x n i) t (tap k.val)

theorem readySeed (u : List Bool) : Rule30.Counter.ready u.length≤seedTime u := Nat.le_add_right _ _

theorem stored (u : List Bool) (b : Bool) :
    snapshot (phase u.length (seedTime u) b) (u.length+1)=u++[b] := by
  have e := readySeed u
  apply List.ext_getElem
  · simp [snapshot]
  intro k l h
  simp only [snapshot,List.getElem_ofFn]
  by_cases g : k<u.length
  · have f := Rule30.Counter.dial_spec u u.length (Rule30.Counter.ready u.length)
      (Rule30.Counter.ready_mono (Nat.sub_le u.length 1)) k g
    have t := below e b 0 (tap k) (by have := Rule30.Counter.increasing g;omega)
    simp only [Nat.add_zero,←Rule30.Counter.read_eq] at t
    rw [List.getElem_append_left g,t]
    simpa [seedTime,List.getElem?_eq_getElem g] using f
  have z : k=u.length := by simp at h;omega
  subst k
  rw [List.getElem_append_right (Nat.le_refl _)]
  simpa only [Nat.sub_self,List.getElem_cons_zero,Rule30.Counter.read_eq] using set e b

variable {x : Row} {n i s : Nat} {b : Bool}

theorem live.recorded (a : live x n i s b) (t : Nat) :
    record x n i t=snapshot (phase i s b+t) (i+1) := by
  unfold record snapshot
  congr 1
  funext k
  rw [Rule30.Counter.read_eq]
  apply a.read
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with l|l
  · have e := Rule30.Counter.increasing l
    omega
  rw [l];exact Int.le_refl _

theorem loaded {u : List Bool} (a : live x n u.length (seedTime u) b) :
    record x n u.length 0=u++[b] := by
  rw [a.recorded,Nat.add_zero,stored]

theorem live.all (a : live x n i s b) (h : Rule30.Counter.ready i≤s) (t : Nat)
    (v : List Bool) (l : v.length=i+1) :
    ∃d<2^(i+1),record x n i (t+d)=v ∧
      ∀j<2^(i+1),record x n i (t+j)=v → j=d := by
  have m : Rule30.Counter.start v.length≤phase i s b+t := by
    rw [l,Rule30.Counter.start,Nat.add_sub_cancel]
    exact Nat.le_trans h (Nat.le_trans
      (show s≤phase i s b by
        unfold phase
        split
        · exact Nat.le_refl _
        exact Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have g := Rule30.Counter.scan v (phase i s b+t) m
  rw [l] at g
  simp only [a.recorded,←Nat.add_assoc]
  exact g

end Adjust.Quarter.Duet.Bridge.Address
end Rule30.LampStop.Carrier29.Rim
