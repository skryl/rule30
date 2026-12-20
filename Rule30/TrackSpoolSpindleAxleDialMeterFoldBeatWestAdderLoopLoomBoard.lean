import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomRun

/-!
One ordinary orbit, ultimately periodic on the west and blank
to the east. The repeating command block is fixed independently
of the initial Boolean state and the number of requested visits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
set_option maxRecDepth 5800
set_option maxHeartbeats 2400000

def plant (p : Stream) (h : Bool) : Row := fun i=>
  if i≤0 then tape p i else if i=8 then h else decide (i=5 ∨ i=6)
def board (s : Code) (h : Bool) := plant (loop s) h

variable {x : Row} {t : Nat} {j : Int} {s : Code} {h : Bool} {p : Stream}

theorem initial (p : Stream) (h : Bool) : Held (plant p h) 0 0 p h := by
  have z : ray (plant p h) 0=plant p h := by funext i;simp [ray,Rule30.run]
  refine ⟨realize (by rw [z];intro i a;exact if_pos a),?_⟩
  rw [read8,read4,read4,z]
  rfl

theorem outside (z : s≠[]) :
    ∃d k:Nat,0<k ∧ d+k≤2*4^ticks s ∧ ∀b,
      Rule30.Pulse.Blank (board s b) 8 ∧
      ∀i:Int,i≤ -(d:Int) → board s b (i-↑k)=board s b i := by
  obtain ⟨d,k,a,l,e⟩ := loopPeriod z
  refine ⟨d,k,a,l,fun b=>⟨?_,?_⟩⟩
  · intro i r
    rw [board,plant,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]
  intro i r
  rw [board,plant,plant,if_pos (by omega),if_pos (by omega)]
  exact e i r

theorem independent (s : Code) (b : Bool) :
    board s b 8=b ∧ ∀i,i≠8 → board s b i=board s false i := by
  refine ⟨rfl,?_⟩
  intro i a
  simp [board,plant,a]

theorem runAll (z : s≠[]) (h : Bool) (k : Nat) :
    let x := board s h
    let t := ticks s*k
    let j := 6*(s.length:Int)*↑k
    Rule30.run x t (j+8-↑t)=state s h k ∧ Trace x t j (state s h k) s := by
  obtain ⟨a,d⟩ := (initial (loop s) h).forever z k
  simpa only [Nat.zero_add,Int.zero_add] using And.intro a.read d

theorem Held.resume (g : Held x t j p h) (d : Bool) :
    Held (alter x t (j+8) d) 0 j p d := by
  have z := sites x t (j+8) d
  have k : Carrier.Agree j (ray (alter x t (j+8) d) 0) (ray x t) :=
    fun i l=>z.2 i (by omega)
  have a : Running x t j [] h := ⟨trivial,g.data⟩
  refine ⟨?_,(a.resume d).data⟩
  intro i
  rw [←g.input,port,port]
  have w := k.after i
  rw [←Carrier.add,←Carrier.add] at w
  exact Prod.ext (w _ (by omega)) (w _ (by omega))

theorem Held.changed {a : Instruction} (g : Held x t j (emit a p) h) :
    let i : Int := j+8-↑t
    let y := Guard.trial x t i (!h)
    Rule30.run x t i=h ∧ y i=(!h) ∧ (∀k,k≠i → y k=Rule30.run x t k) ∧
    Rule30.run y 9 (i-7)≠Rule30.run x (t+9) (i-7) := by
  have e := (g.resume (!h)).step.1
  rw [Nat.zero_add,location] at e
  have z := g.step.1
  rw [ray] at z
  refine ⟨g.read,if_pos rfl,fun _ l=>if_neg l,?_⟩
  rw [show j+8-↑t-7=j+10-↑(t+9:Nat) by omega,e,z,Instruction.input,Instruction.input,
      ←nextMode,←nextMode]
  cases h <;> cases polarity a.data a.invert <;> decide

theorem test (a : Instruction) (v : Code) (b : Bool) (k : Nat) :
    let s := a::v
    let x := board s b
    let t := ticks s*k
    let i : Int := 6*(s.length:Int)*↑k+8-↑t
    let h := state s b k
    let y := Guard.trial x t i (!h)
    Rule30.run x t i=h ∧ y i=(!h) ∧ (∀r,r≠i → y r=Rule30.run x t r) ∧
    Rule30.run y 9 (i-7)≠Rule30.run x (t+9) (i-7) := by
  let s := a::v
  have l : s≠[] := by simp [s]
  have g := ((initial (loop s) b).forever l k).1
  simp only [Nat.zero_add,Int.zero_add] at g
  rw [←fixed l,show block s (loop s)=emit a (block v (loop s)) from rfl] at g
  simpa only [show emit a (block v (loop s))=loop s from fixed l] using g.changed

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
