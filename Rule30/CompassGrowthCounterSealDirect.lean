import Rule30.CompassGrowthCounterSealScan

/-!
The direct compiler uses a prescribed visit, label, total and loss.
An invariant justifying these numbers is needed only for correctness.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Guard (stamp address)
open Ruler (frame)
variable {k : Nat} (p : Program k) (c : State k) (i : Nat)

def mount (loss : Nat) (q : Label k) (m : Nat) : Board :=
  ⟨(initial p c).data,Guard.start p c,
    max (Guard.start p c) (Compare.date p c.pc (total c) i loss q m),
    Guard.depth (Compare.index k (total c) i),Clock.upper p c,Nat.le_max_left _ _⟩

structure Mounted (b : Board) : Prop where
  row : b.x=(initial p c).data
  start : b.start=Guard.start p c
  delay : b.delay=stamp p c i
  depth : b.depth=Compare.extent p c i
  test : branch (p (source p c i).pc)=true

theorem growth {j : Nat} (g : j<i) :
    address p c j<address p c i ∧ stamp p c j<stamp p c i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a := (Guard.growth p c i).1
    have t : stamp p c i<stamp p c (i+1) := by
      obtain ⟨l,r⟩ := (installed p c).schedule i
      unfold stamp
      omega
    by_cases e : j=i
    · rw [e];exact ⟨a,t⟩
    obtain ⟨b,d⟩ := ih (by omega)
    exact ⟨Nat.lt_trans b a,Nat.lt_trans d t⟩

theorem launched (h : 0<i) : Guard.start p c≤stamp p c i := by
  let j := address p c i
  have a : address p c 0<j := (growth p c i h).1
  have l : 16*Compare.scale (address p c 0)≤Compare.scale j := by
    rw [Compare.scale,Compare.scale,show 16=2^4 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := (Compare.range p c 0).2.1
  have y : Compare.scale j<Compare.absolute p c i := (Compare.range p c i).1
  unfold Compare.absolute at *
  omega

theorem ray :
    ((Compare.visited p c i).field (limit k)).ray= -↑(Compare.extent p c i) := by
  change Fast.Delay.ray (limit k) (state (initial p c) i)=_
  rw [(Guard.stage p c i).address]
  change (0:Int)-↑(Compare.extent p c i)=_
  omega

theorem physical :
    frame (initial p c).data (stamp p c i)=frame (Compare.visited p c i).data 1 :=
  ((installed p c).visits i).1.symm

theorem wire (d : branch (p (source p c i).pc)=true) :
    output (program p) (Compare.visited p c i)= -↑(Compare.extent p c i) := by
  have e := Guard.port_at p c i d
  have h := Compare.live p c i
  have y := Holds.recovered h (Table.signal (program p) (Compare.visited p c i))
  rw [unchanged] at y
  change port (Compare.output p c i)=_ at e
  rw [Compare.relation,port,h.access,y.2.1] at e
  exact e

variable {p c i} {loss : Nat} {q : Label k} {m : Nat} {b : Board}

theorem mounted (v : Compare.Direct p c i loss q m) :
    Mounted p c i (mount p c i loss q m) := by
  refine ⟨rfl,rfl,?_,?_,v.test⟩
  · change max _ (Compare.date _ _ _ _ _ _ _)=_
    rw [v.timing,Nat.max_eq_right (launched p c i v.positive)]
  change Guard.depth (Compare.index k (total c) i)=_
  rw [←Compare.indexed,←v.fixed]
  rfl

namespace Mounted
variable (h : Mounted p c i b)
include h

theorem positive : 0<b.depth := by
  have a := (Guard.bounds (address p c i)).1
  rw [h.depth,Compare.extent]
  omega

theorem reading : frame b.x b.delay (-↑b.depth)=decide (Compare.active p c i=0) := by
  rw [h.row,h.delay,h.depth,physical,←wire p c i h.test]
  change signal (program p) (Compare.visited p c i)=_
  rw [Holds.written (Compare.live p c i),same_expected,expected,Compare.current,if_pos h.test]
  rfl

theorem event : Stop.detector.eventually b.seed ↔ 0<Compare.active p c i := by
  rw [b.exact,h.reading]
  simp [Nat.pos_iff_ne_zero]

theorem interval {j : Nat} (l : j≤i) :
    stamp p c j≤b.delay ∧ -(b.depth:Int)≤((Compare.visited p c j).field (limit k)).ray := by
  rw [h.delay,h.depth,ray]
  by_cases e : j=i
  · rw [e];exact ⟨Nat.le_refl _,Int.le_refl _⟩
  obtain ⟨a,d⟩ := growth p c i (j:=j) (by omega)
  have z := Guard.order a
  unfold Compare.extent
  omega

end Mounted
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
