import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCycle

/-! Ordinary infinite rows with two literal input slots and one redundant low cell. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
set_option maxRecDepth 5900
set_option maxHeartbeats 2350000

def plant (p : Stream) (r : Reg) : Row := fun i=>
  if i≤0 then tape p i else if i=8 ∨ i=10 then r.lo else if i=16 then r.hi
  else decide (i=5 ∨ i=6 ∨ 11≤i ∧ i≤14)
def board (s : Script) (r : Reg) := plant (cycle s) r
def Placed (x : Row) (p : Stream) (r : Reg) := ∀i,i≤16 → x i=plant p r i

variable {x : Row} {n : Nat} {r : Reg} {s : Script} {p : Stream}

theorem setup (g : Placed (ray x n) p r) : Slot x n 0 p r := by
  refine ⟨realize (fun i a=>(g i (by omega)).trans (if_pos a)),?_⟩
  rw [sample,read8,read8,read4,read4,read4,read4]
  repeat rw [g _ (by decide)]
  rfl

theorem initial (p : Stream) (r : Reg) : Slot (plant p r) 0 0 p r := by
  apply setup
  intro i e
  simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]

theorem literal (p : Stream) (r : Reg) :
    plant p r 8=r.lo ∧ plant p r 10=r.lo ∧ plant p r 16=r.hi ∧
    (∀i,i≠8 → i≠10 → i≠16 → plant p r i=plant p ⟨false,false⟩ i) ∧
    Pulse.Blank (plant p r) 16 := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro i a b c
    simp [plant,a,b,c]
  intro i l
  rw [plant,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem outside (l : s≠[]) :
    ∃d k:Nat,0<k ∧ d+k≤2*4^(14*s.length) ∧ ∀r,
      Pulse.Blank (board s r) 16 ∧
      ∀i:Int,i≤ -(d:Int) → board s r (i-↑k)=board s r i := by
  obtain ⟨d,k,a,b,c⟩ := (initial (cycle s) ⟨false,false⟩).regular l
  rw [Nat.zero_add] at b
  refine ⟨d,k,a,b,fun r=>⟨(literal _ _).2.2.2.2,?_⟩⟩
  intro i h
  unfold board
  rw [(literal _ _).2.2.2.1 _ (by omega) (by omega) (by omega),
    (literal _ r).2.2.2.1 _ (by omega) (by omega) (by omega)]
  exact c i h

theorem every (l : s≠[]) (r : Reg) (k : Nat) :
    let x := board s r
    let t := 14*s.length*k
    let j := 6*(s.length:Int)*↑k
    read x t j=orbit s r k ∧ Trace x t j (orbit s r k) s := by
  obtain ⟨a,b⟩ := (initial (cycle s) r).forever l k
  simpa only [Nat.zero_add,Int.zero_add] using And.intro a.readout b

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
