import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopFixed

/-!
At any cut in the execution the generated flag can be tested by
changing a single physical bit. Neither the pulse tape nor any other
register cell is changed. A change necessarily flips the next first
sum digit and the whole suffix obeys its conditional arithmetic laws.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5500
set_option maxHeartbeats 2450000

variable {x y : Row} {t u : Nat} {j : Int} {s v : Code} {h : Bool}
  {l : List Op} {a : Instruction}

theorem sameInput (p : Carrier.Agree j (ray y u) (ray x t)) (g : Feed x t j l) :
    Feed y u j l := by
  induction l generalizing t u with
  | nil => trivial
  | cons q l ih =>
    rw [Feed] at g ⊢
    have f : Carrier.Agree j (ray y (u+1)) (ray x (t+1)) := by
      rw [Carrier.add,Carrier.add]
      exact p.after 1
    exact ⟨by rw [port,p _ (by omega),p _ (by omega)];exact g.1,ih f g.2⟩

theorem Running.resume (g : Running x t j s h) (d : Bool) :
    Running (alter x t (j+8) d) 0 j s d := by
  have z := sites x t (j+8) d
  have k : Carrier.Agree j (ray (alter x t (j+8) d) 0) (ray x t) :=
    fun i l=>z.2 i (by omega)
  refine ⟨sameInput k g.input,?_⟩
  have a := g.data
  simp only [read8,read4,entry,acc,Prod.mk.injEq] at a ⊢
  rw [show j+4+4=j+8 by omega,z.1]
  exact ⟨⟨(z.2 _ (by omega)).trans a.1.1,(z.2 _ (by omega)).trans a.1.2.1,
    (z.2 _ (by omega)).trans a.1.2.2.1,(z.2 _ (by omega)).trans a.1.2.2.2⟩,
    (z.2 _ (by omega)).trans a.2.1,(z.2 _ (by omega)).trans a.2.2.1,
    (z.2 _ (by omega)).trans a.2.2.2.1,rfl⟩

theorem Running.diagnostic (g : Running x t j s h) (d : Bool) :
    let p : Int := j+8-↑t
    let y := Guard.trial x t p d
    Rule30.run x t p=h ∧ y p=d ∧
    (∀i,i≠p → y i=Rule30.run x t i) ∧
    Trace (alter x t (j+8) d) 0 j d s ∧
    Rule30.run y (ticks s) (j+6*↑s.length+8-↑(t+ticks s:Nat))=final d s := by
  have a := g.resume d
  have b : ray (alter x t (j+8) d) (ticks s) (j+6*↑s.length+8)=final d s := by
    simpa [ray] using a.last
  rw [location] at b
  exact ⟨g.read,if_pos rfl,fun _ r=>if_neg r,a.trace,b⟩

theorem Running.changed (g : Running x t j (a::v) h) :
    let p : Int := j+8-↑t
    let y := Guard.trial x t p (!h)
    let q : Int := j+10-↑(t+9:Nat)
    Rule30.run y 9 q≠Rule30.run x (t+9) q := by
  have z := (g.resume (!h)).step.1
  rw [Nat.zero_add,location] at z
  have p := g.step.1
  rw [ray] at p
  dsimp only
  rw [z,p,Instruction.input,Instruction.input,←nextMode,←nextMode]
  cases h <;> cases polarity a.data a.invert <;> decide

theorem Running.atCut (g : Running x t j (s++a::v) h) :
    let tick := t+ticks s
    let site := j+6*↑s.length+8-↑tick
    let bit := Rule30.run x tick site
    let y := Guard.trial x tick site (!bit)
    bit=final h s ∧ Rule30.run y 9 (site-7)≠Rule30.run x (tick+9) (site-7) := by
  have e := g.after
  have r := e.read
  rw [ray] at r
  dsimp only
  rw [r,show j+6*↑s.length+8-↑(t+ticks s:Nat)-7=
    j+6*↑s.length+10-↑(t+ticks s+9:Nat) by omega]
  exact ⟨rfl,e.changed⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
