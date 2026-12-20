import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoLoop
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulsePersist

/-!
An intervention on the three register cells at any poll still
leaves an exact trajectory for all later polls. Choose a comparison
row with the desired state at the edit. Its clock is identical
on every ray to the east of the three cells, for all time.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (Has)
open Ruler (frame)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200

variable {s u : Pulse.State} {k : Nat} {z : Row}

theorem reachable (h : u.en=(exec s k).en) :
    ∃r : Pulse.State, r.en=s.en ∧ exec r k=u := by
  induction k generalizing u with
  | zero => exact ⟨u,h,rfl⟩
  | succ k ih =>
    have e : op (exec u 7)=u := (eight u 0)
    have l : (exec u 7).en=(exec s k).en := by
      have g := congrArg Pulse.State.en e
      rw [h,exec] at g
      change (!(exec u 7).en)=(!(exec s k).en) at g
      exact Bool.not_inj g
    obtain ⟨r,a,b⟩ := ih l
    exact ⟨r,a,by rw [exec,b,e]⟩

theorem execAdd (s : Pulse.State) (k m : Nat) :
    exec s (k+m)=exec (exec s k) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,exec,ih,exec]

theorem clockEq (h : u.en=s.en) : Agree (endless u) (endless s) 9 := by
  intro i l
  simp only [endless,patch,if_neg (show ¬i<4 by omega)]
  split
  · have f : header u >>> 5 = header s >>> 5 := by
      rcases s with ⟨p,b,d,a⟩
      rcases u with ⟨p',b',d',a'⟩
      change p'=p at h
      subst p'
      revert p b d a b' d' a'
      decide +kernel
    have q := congrArg (fun v : Nat=>v.testBit ((i-4).toNat-5)) f
    dsimp only at q
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 5+((i-4).toNat-5)=(i-4).toNat by omega] at q
  rfl

theorem clockAt (h : u.en=s.en) (k : Nat) :
    Agree (poll (endless u) k) (poll (endless s) k) (site k+3) := by
  intro i l
  apply light_cone
  intro j r _
  exact clockEq h j (by unfold site at l;omega)

def place (z : Row) (j : Int) (u : Pulse.State) : Row := fun i=>
  if j≤i ∧ i<j+3 then u.bits.testBit (i-j).toNat else z i
def edit (s : Pulse.State) (k : Nat) (u : Pulse.State) :=
  place (poll (endless s) k) (site k) u

theorem installed (h : u.en=(exec s k).en) :
    ∃r : Pulse.State,exec r k=u ∧
    Agree (edit s k u) (poll (endless r) k) (site k) := by
  obtain ⟨r,e,f⟩ := reachable h
  have g := infinite r k
  rw [f] at g
  refine ⟨r,f,?_⟩
  intro i l
  rw [edit,place]
  split
  · have a := g (i-site k).toNat (by omega)
    rwa [show site k+↑(i-site k).toNat=i by omega] at a
  exact clockAt e.symm k i (by omega)

theorem copy {r : Pulse.State} {t : Nat}
    (h : Agree z (Rule30.run (poll (endless r) k) t) (site k+↑t))
    (m : Nat) (l : t≤12288*m) :
    Has (Rule30.run z (12288*m-t)) (site (k+m)) 5 (exec (exec r k) m).bits := by
  have e := infinite r (k+m)
  rw [execAdd] at e
  intro i q
  rw [e _ q]
  have a : poll (endless r) (k+m) =
      Rule30.run (Rule30.run (poll (endless r) k) t) (12288*m-t) := by
    rw [poll,poll,←run_add,←run_add,Nat.add_sub_of_le l,
      show time k+12288*m=time (k+m) by unfold time;omega]
  rw [a]
  symm
  apply light_cone
  intro p g _
  exact h _ (by unfold site time at *;omega)

theorem reload (h : u.en=(exec s k).en) (m : Nat) :
    Has (Rule30.run (edit s k u) (12288*m)) (site (k+m)) 5 (exec u m).bits := by
  obtain ⟨r,e,f⟩ := installed h
  subst u
  exact copy (t:=0) (by rw [Int.natCast_zero,Int.add_zero];exact f) m (by omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
