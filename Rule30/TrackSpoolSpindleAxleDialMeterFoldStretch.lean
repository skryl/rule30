import Rule30.TrackSpoolSpindleAxleDialMeterFoldCommand
import Rule30.TrackSpoolSpindleAxleDialMeterFoldScale

/-!
A physical sparse timing encoder. Stretching changes only the number
of fixed timing pairs per record, never the number of operands. The
large universal bound is deliberately symbolic.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Bank (Boot act)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def record (m : Nat) (r : Order) := Dial.command r.1 ++ Cycle.loop r.2 (8*m)
def chain (m : Nat) (w : ListOf) := w.flatMap (record m) ++ Fold.stop
def span (m n : Nat) := (2644+5216*m)*n+1630
def elapsed (m n : Nat) := (1752+3456*m)*n+1080
def site (T m n : Nat) := register T-↑(span m n)
def epoch (T m n : Nat) := beginAt T+elapsed m n

theorem unitScore (m : Nat) (r : Order) (b : Bool) :
    cells (record m r)=2644+5216*m ∧
    finish (record m r) (key b)=key (act r.1 b) ∧
    (time (record m r) (key b):Int)=1752+3456*↑m+96*↑m*charge r.2 (act r.1 b) := by
  have h := operation r.1
  have p := plus (Dial.command r.1) (Cycle.loop r.2 (8*m)) (key b)
  have z := Cycle.wait r.2 (act r.1 b) (8*m)
  rw [record,p.1,p.2.2,p.2.1,h.1,(h.2 b).2,(h.2 b).1,z.1,z.2.1,
    Int.natCast_add,z.2.2,Int.natCast_mul,←Int.mul_assoc 12,show 12*↑(8:Nat)=(96:Int) by decide]
  exact ⟨by omega,rfl,by omega⟩

theorem score (m : Nat) (w : ListOf) (b : Bool) :
    cells (chain m w)=span m w.length ∧ finish (chain m w) (key b)=2 ∧
    (time (chain m w) (key b):Int)=↑(elapsed m w.length)+96*↑m*count w b+12*↑(value w b).toNat := by
  unfold span elapsed
  induction w generalizing b with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,count,Int.mul_zero,Int.add_zero]
    cases b <;> exact ⟨rfl,rfl,rfl⟩
  | cons r w ih =>
    have h := unitScore m r b
    have p := plus (record m r) (chain m w) (key b)
    have z := ih (act r.1 b)
    rw [chain,List.flatMap_cons,List.append_assoc,←chain,p.1,p.2.2,p.2.1,h.1,h.2.1,
      z.1,z.2.1,Int.natCast_add,h.2.2,z.2.2,value,count,List.length_cons,
      Nat.mul_succ,Nat.mul_succ,Int.mul_add (96*↑m)]
    exact ⟨by omega,rfl,by omega⟩

theorem across {x : Row} {T L : Nat} {b : Bool} (h : Boot x T L b)
    (m : Nat) (w : ListOf) (d : 0≤count w b) :
    let y := mount x T (cap (chain m w))
    12∣epoch T m w.length ∧
    Input y (site T m w.length) (epoch T m w.length+wait (m*(count w b).toNat) (value w b)) true := by
  obtain ⟨l,u,z⟩ := score m w b
  have v := route (d:=true) h u
  have a : (↑(m*(count w b).toNat):Int)=↑m*count w b := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg d]
  rw [Int.mul_assoc 96,←a] at z
  rw [show Meter.stop T (chain m w)=site T m w.length by unfold Meter.stop site;rw [l],
    show total T b (chain m w)=epoch T m w.length+wait (m*(count w b).toNat) (value w b) by
      unfold total epoch wait;omega] at v
  exact ⟨by have g := v.1.aligned;unfold wait at g;omega,v⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
