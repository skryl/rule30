import Rule30.TrackSpoolSpindleAxleDialMeterCycleSwitch

/-!
Change the timing pitch, not the Boolean program. Each record still
has just one binary operation and one operand. A constant set of
sixteen signed timing pairs follows the operation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Bank (act Boot)
open Ruler (frame)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

def loop (s : Sign) : Nat → Program
  | 0 => []
  | i+1 => delay s ++ loop s i
def unit (r : Order) := command r.1 ++ loop r.2 16
def chain (w : ListOf) := w.flatMap unit ++ exit
def span (n : Nat) := 13076*n+346
def elapsed (n : Nat) := 8664*n+228
def site (T n : Nat) := register T-↑(span n)
def epoch (T n : Nat) := beginAt T+elapsed n

theorem wait (s : Sign) (b : Bool) (n : Nat) :
    cells (loop s n)=652*n ∧ finish (loop s n) (key b)=key b ∧
    (time (loop s n) (key b):Int)=432*↑n+12*↑n*charge s b := by
  induction n with
  | zero => simp [loop,cells,time,finish]
  | succ n ih =>
    have p := plus (delay s) (loop s n) (key b)
    have a := waitScore s
    rw [loop,p.1,p.2.2,p.2.1,a.1,(a.2 b).1,ih.1,ih.2.1,Int.natCast_add,
      (a.2 b).2,ih.2.2,Int.natCast_add,Int.natCast_one,
      Int.mul_add 12,Int.add_mul,Int.mul_one]
    exact ⟨by omega,rfl,by omega⟩

theorem unitScore (r : Order) (b : Bool) :
    cells (unit r)=13076 ∧ finish (unit r) (key b)=key (act r.1 b) ∧
    (time (unit r) (key b):Int)=8664+192*charge r.2 (act r.1 b) := by
  have h := operation r.1
  have p := plus (command r.1) (loop r.2 16) (key b)
  have z := wait r.2 (act r.1 b) 16
  rw [unit,p.1,p.2.2,p.2.1,h.1,(h.2 b).2,(h.2 b).1,z.1,z.2.1,
    Int.natCast_add,z.2.2]
  exact ⟨rfl,rfl,by omega⟩

theorem score (w : ListOf) (b : Bool) :
    cells (chain w)=span w.length ∧
    finish (chain w) (key b)=Ruler.pulse (!(value w b)) ∧
    (time (chain w) (key b):Int)=↑(elapsed w.length)+192*count w b := by
  unfold span elapsed
  induction w generalizing b with
  | nil => cases b <;> exact ⟨rfl,rfl,rfl⟩
  | cons r w ih =>
    have h := unitScore r b
    have p := plus (unit r) (chain w) (key b)
    have z := ih (act r.1 b)
    rw [chain,List.flatMap_cons,List.append_assoc,←chain,p.1,p.2.2,p.2.1,h.1,h.2.1,
      z.1,z.2.1,Int.natCast_add,h.2.2,z.2.2,value,count,List.length_cons]
    exact ⟨by omega,rfl,by omega⟩

theorem across {x : Row} {T L : Nat} {b : Bool} (h : Boot x T L b)
    (w : ListOf) (d : 0≤count w b) :
    let y := mount x T (cap (chain w))
    12∣epoch T w.length ∧
    Input y (site T w.length) (epoch T w.length+192*(count w b).toNat) (value w b) := by
  obtain ⟨l,u,z⟩ := score w b
  have v := route h u
  rw [show stop T (chain w)=site T w.length by unfold stop site;rw [l],
    show total T b (chain w)=epoch T w.length+192*(count w b).toNat by
      unfold total epoch;omega] at v
  exact ⟨by have := v.1.aligned;omega,v⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
