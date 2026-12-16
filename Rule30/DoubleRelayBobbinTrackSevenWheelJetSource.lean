import Rule30.DoubleRelayBobbinTrackSevenWheelJetStation

/-! The very first strobe of every live command is already far enough. No need even to wait for the first retry. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

open Rotor.Front.Pair.Compass
open East (stepSize)
variable {P v : Word} {H : Prop} (t : Duo.Tuned P) (h : Emitter P v H)

include h in
theorem opening (i : Nat) :
    East.tick P v i=stepSize P v i*(Queue.body (expanded P v i)+4)+1 := by
  rw [East.clock,East.stamp h,stepSize,←Nat.mul_assoc]

include t in
theorem scale (i : Nat) : 2^60≤stepSize P v i := by
  rw [East.power v t]
  exact Nat.pow_le_pow_right (by decide) (show 60≤East.exponent P v i by
    unfold East.exponent;omega)

include h in
theorem live_date (i : Nat) : 8*stepSize P v i<East.tick P v i := by
  have a : 4≤Queue.body (expanded P v i) := by
    cases z : expanded P v i with
    | nil => exact False.elim (Duo.live h i z)
    | cons b w => rw [Queue.body];omega
  have g := Nat.mul_le_mul_left (stepSize P v i) (show 8≤Queue.body (expanded P v i)+4 by omega)
  rw [opening h,Nat.mul_comm 8]
  omega

include t h in
theorem space (i k : Nat) : (2:Int)^60≤East.site P v i k := by
  have := live_date h i
  have := scale (v:=v) t i
  have := East.radius P v i
  rw [East.site,East.tap,East.date]
  omega

def request (t : Duo.Tuned P) (h : Emitter P v H) (i k : Nat) : Plan :=
  ⟨East.date P v i k,East.site P v i k,East.lattice t v i k,space t h i k⟩

theorem sample (i k : Nat) :
    (request t h i k).bit (East.row P v)=Duo.samples P v true i := East.copy P v i k

theorem phase_eq (i k : Nat) :
    (phase (request t h i k).m).val=East.tick P v i%7 :=
  (request t h i k).phase_eq.trans (East.mod7 ..)

variable (p : Program) (a : Harbor.Lane)
def send (t : Duo.Tuned P) (h : Emitter P v H) (p : Program) (a : Harbor.Lane) (i k : Nat) := (request t h i k).install (East.row P v) p a

theorem preserves (i k j u : Nat) (l : j≤i) :
    run (send t h p a i k) u ((East.gate P v).tap (3*j+1)+↑u)=
    run (East.row P v) u ((East.gate P v).tap (3*j+1)+↑u) := by
  apply Plan.keep
  rw [Plan.tap,request]
  dsimp only
  rw [East.site]
  rcases Nat.lt_or_eq_of_le l with r|rfl
  · have := (East.gate P v).decreasing (show 3*j+1<3*i+1 by omega)
    omega
  omega

theorem command (i k j r : Nat) (l : j≤i) :
    run (send t h p a i k) (East.date P v j r) (East.site P v j r)=
    ForwardLoom.Spur.heads (Duo.program P) (Duo.tape v) j :=
  (preserves t h p a i k j _ l).trans (East.bit h j r)

theorem wired (i k : Nat) :
    let m := (request t h i k).m
    Diagonal.data (send t h p a i k) m=ForwardLoom.Spur.heads (Duo.program P) (Duo.tape v) i ∧
    Diagonal.enable (send t h p a i k) m=true ∧
    Ferry.Equipped (send t h p a i k) p (m+1)
      (p.next (phase m) (Harbor.state a) (Duo.samples P v true i)) := by
  have b := (request t h i k).column (East.row P v) p a
  have g := (request t h i k).enter (East.row P v) p a
  rw [Plan.result,sample] at g
  exact ⟨b.1.trans (East.bit h i k),b.2,g⟩

end Rule30.TrackChime.Seven.Wheel.Jet
