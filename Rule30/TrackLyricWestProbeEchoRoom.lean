import Rule30.TrackLyricWestProbeEchoDelay

/-! There is time to receive every echo before committing the next
countdown. With a complete eight-phase table the new capture does
not begin until well after the preceding line has finished. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1500

variable {p : CTS.Program} {w P : Word} {k t u d : Nat}

theorem duration (p : CTS.Program) (N k : Nat) : 0<interval p N k :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem physical (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let T := date p w k t
    let D := interval p w.length k
    let H := high (observed p w k t)
    depthAt (trace p w) T D=H ∧
    (∀u,test (feed (trace p w) T D) D u=true ↔ u=D+lag D ∧ line p w k=[]) ∧
    (alarmAt (trace p w) T D=true ↔ line p w k=[]) := by
  let T := date p w k t
  let D := interval p w.length k
  let H := high (observed p w k t)
  let f := feed (trace p w) T D
  have z : 0<D := duration ..
  have h : H=top (record f (D-1)) (D-1) := recordAt _ T z
  obtain ⟨b,y⟩ := bits o i l
  change lead H=_ at b
  change 0<tail H at y
  have a : 2*2^(depth p w.length k)<H := by unfold tail at y;omega
  have e (r : Nat) : test f D r=true ↔ r=D+lag D ∧ line p w k=[] := by
    rw [report (show D=3*2^(depth p w.length k) from rfl) a h,←b,←tail,
      matchGap y,(measurement o i l).2.2]
    rfl
  refine ⟨timed z (by omega) h,e,?_⟩
  change test f D (D+lag D)=true ↔ _
  simp only [e,true_and]

theorem ampleTime (P : Word) (N k : Nat) :
    64*epoch (table P) N k≤epoch (table P) N (k+1) := by
  have l : 12≤capacity (table P) := room (table P) 0 true
  have h : 2≤stride (table P) := by unfold stride;omega
  have u := Nat.pow_le_pow_right (by decide : 0<8) h
  rw [next,Nat.mul_comm 64]
  exact Nat.mul_le_mul_left _ u

theorem slack (o : opening (table P) w k t) (i : 0<k)
    (r : opening (table P) w (k+1) u)
    (e : date (table P) w k t+d=date (table P) w (k+1) u) :
    let R := lag (interval (table P) w.length k)
    R<d ∧ fit (d-R) (depth (table P) w.length (k+1)) ∧
      date (table P) w k t+R+epoch (table P) w.length k<
        date (table P) w (k+1) u-interval (table P) w.length (k+1) := by
  have a := ampleTime P w.length k
  have h := early o i
  have y := early r (Nat.succ_pos _)
  have z := Nat.two_pow_pos (depth (table P) w.length (k+1))
  rw [date,date] at e
  dsimp only [lag,date,interval,fit]
  rw [span _ _ (k+1),span] at a
  rw [span] at h
  rw [span] at y
  rw [span,span] at e ⊢
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay
