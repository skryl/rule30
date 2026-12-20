import Rule30.TrackSpoolSpindleAxleDialMeterFoldGate

/-!
The input to the receiver is always the very same q2 packet.
The complete Boolean result and count arrive encoded only in
its timing. Each Boolean operand still occurs only once.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Bank (act Boot)
open Ruler (frame)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

def stop := [Part.op 1,.op Weighted.plus,.op 1,.op 2,.op 1]
def unit (r : Order) := command r.1 ++ Cycle.loop r.2 8
def chain (w : ListOf) := w.flatMap unit ++ stop
def span (n : Nat) := 7860*n+1630
def elapsed (n : Nat) := 5208*n+1080
def site (T n : Nat) := register T-↑(span n)
def epoch (T n : Nat) := beginAt T+elapsed n

theorem exit : cells stop=1630 ∧ ∀b : Bool,finish stop (key b)=2 ∧
    time stop (key b)=1080+12*b.toNat := by decide +kernel

theorem unitScore (r : Order) (b : Bool) :
    cells (unit r)=7860 ∧ finish (unit r) (key b)=key (act r.1 b) ∧
    (time (unit r) (key b):Int)=5208+96*charge r.2 (act r.1 b) := by
  have h := operation r.1
  have p := plus (command r.1) (Cycle.loop r.2 8) (key b)
  have z := Cycle.wait r.2 (act r.1 b) 8
  rw [unit,p.1,p.2.2,p.2.1,h.1,(h.2 b).2,(h.2 b).1,z.1,z.2.1,
    Int.natCast_add,z.2.2]
  exact ⟨rfl,rfl,by omega⟩

theorem score (w : ListOf) (b : Bool) :
    cells (chain w)=span w.length ∧ finish (chain w) (key b)=2 ∧
    (time (chain w) (key b):Int)=↑(elapsed w.length)+96*count w b+12*↑(value w b).toNat := by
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
    Input y (site T w.length) (epoch T w.length+wait (count w b).toNat (value w b)) true := by
  obtain ⟨l,u,z⟩ := score w b
  have v := route (d:=true) h u
  rw [show Meter.stop T (chain w)=site T w.length by unfold Meter.stop site;rw [l],
    show total T b (chain w)=epoch T w.length+wait (count w b).toNat (value w b) by
      unfold total epoch wait;omega] at v
  exact ⟨by have a := v.1.aligned;unfold wait at a;omega,v⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
