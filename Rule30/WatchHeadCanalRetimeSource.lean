import Rule30.WatchHeadCanalRetimeChain

import Rule30.WatchHeadCanalMeterThirteenSplitLineResult

/-! Attach the diagnostic schedules to two genuine packet dates.
Only cases in which the source sends a packet enter these gates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Meter.Thirteen.Link (bearing distance)
open Meter.Thirteen.Split

def inlet (n : Nat) := bearing n-41
def road (x : Row) (n : Nat) (G : Nat → Gate) (t : Nat) :=
  if t<155 then run x t else flight (run x 155) (inlet n) G (t-155)

def exitBit (G : Nat → Gate) (n : Nat) (a : Bool) := bits G a (distance n+1)
def endTime (n : Nat) (u : Bool) := 1690+1677*n+13*u.toNat
def finite (G : Nat → Gate) (n : Nat) := ∀j,distance n<j → G j=.wire

variable {x : Row} {a : Bool} {n : Nat}

theorem after (x : Row) (n : Nat) (G : Nat → Gate) (i : Nat) :
    road x n G (155+i)=flight (run x 155) (inlet n) G i := by
  rw [road,if_neg (by omega),show 155+i-155=i by omega]

theorem original (x : Row) (n : Nat) : road x n (fun _ => .wire)=run x := by
  funext i
  rw [road,unedited]
  split
  · rfl
  rw [←run_add,show 155+(i-155)=i by omega]

theorem enters (h : Line.Start x n (a,true)) :
    Ready (run x 155) (inlet n) a := by
  have p := (h.arrive (Line.ordinary _) 0).2
  rw [h.real] at p
  simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at p
  cases a
  · rw [show 155=Line.launch false+13 by decide,run_add]
    exact aged p
  exact fresh p

theorem stationReport (h : Line.Start x n (a,true)) (G : Nat → Gate) (j : Nat) :
    let b := station (inlet n) (j+1)
    let t := 155+whenSent G a j
    let y := road x n G
    Pulse (y t) b ∧ ∀i<t,¬hit (y i) b := by
  have k := (enters h).arrives G j
  dsimp only
  rw [after]
  refine ⟨k.1,?_⟩
  intro i l
  by_cases v : i<155
  · have p := (h.arrive (Line.ordinary _) (j+1)).1.2
    rw [h.real] at p
    rw [road,if_pos v]
    exact p i (by unfold Line.launch;omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  rw [after]
  exact k.2 _ (by omega)

theorem place (n : Nat) : station (inlet n) (distance n+1)=0 := by
  unfold station inlet bearing distance;omega

theorem finishTime (G : Nat → Gate) (n : Nat) (a : Bool) :
    155+whenSent G a (distance n)=endTime n (exitBit G n a) := by
  unfold whenSent due endTime exitBit distance
  omega

theorem detector (h : Line.Start x n (a,true)) (G : Nat → Gate) :
    let y := road x n G
    let t := endTime n (exitBit G n a)
    Pulse (y t) 0 ∧ ∀i<t,¬hit (y i) 0 := by
  have v := stationReport h G (distance n)
  dsimp only at v
  rwa [place,finishTime] at v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
