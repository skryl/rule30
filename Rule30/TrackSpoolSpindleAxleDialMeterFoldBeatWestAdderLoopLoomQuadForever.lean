import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCircuit

/-! Repeat the complete two-way arithmetic path without any new input. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
set_option maxRecDepth 6900
set_option maxHeartbeats 2900000

theorem shapeEmit (a : Instruction) : Shape (emit a) a.cost 3 := by
  refine ⟨by unfold Instruction.cost;omega,skip_emit a,?_⟩
  intro m p q h
  have f := (h.cat (zero::short a.data)).lower (m:=6*a.data.length+m) (k:=1)
    (by rw [List.length_cons,shortLength];omega)
  have l : (selectRail (polarity a.data a.invert)).length=8 := by
    cases polarity a.data a.invert <;> rfl
  exact (f.cat (selectRail (polarity a.data a.invert))).lower (k:=2)
    (by rw [l,Instruction.cost];omega)

theorem shapeBlock (s : Code) : Shape (block s) (ticks s) (3*s.length) := by
  induction s with
  | nil =>
    refine ⟨by simp [ticks],?_,?_⟩
    · intro p;funext i;simp [skip,block,Loom.lower,ticks]
    intro m p q h
    simpa [block,ticks]
  | cons a s ih =>
    rw [List.length_cons,ticks,show 3*(s.length+1)=3+3*s.length by omega]
    exact (shapeEmit a).compose ih

theorem shapePass : Shape pass 17 6 :=
  (shapeLane bridge (by decide)).compose (shapeLane chute (by decide))

theorem shapeReceive (f : Map) : Shape (receive f) (cost f) 3 := by
  have z : (relay f).length=cost f := (reception f false).1
  rw [←z]
  exact shapeLane _ (by rw [z];unfold cost;split <;> decide)

theorem Task.shape (a : Task) : Shape a.stream a.span a.pairs := by
  have z := (shapeDrive a.issue).compose
    (shapePass.compose ((shapeBlock a.code).compose (shapeReceive a.reply)))
  rw [show 84+(17+(ticks a.code+cost a.reply))=a.span by unfold span;omega,
    show 18+(6+(3*a.code.length+3))=a.pairs by unfold pairs;omega] at z
  exact z

theorem Task.lag (a : Task) : a.pairs<a.span := by
  have h := (shapeBlock a.code).stride
  unfold pairs span;omega

def Task.tower (a : Task) : Nat → Stream
  | 0 => fun _=>zero
  | n+1 => a.stream (a.tower n)
def Task.loop (a : Task) : Stream := fun i=>a.tower (i+1) i
def Task.state (a : Task) (r : Reg) : Nat → Reg
  | 0 => r
  | n+1 => a.value (a.state r n)

variable {x : Row} {t : Nat} {j : Int} {r : Reg} {a : Task} {n m : Nat}

theorem Task.stable (a : Task) (e : n≤m) : Same n (a.tower n) (a.tower m) := by
  have z := a.lag
  induction n generalizing m with
  | zero => intro i h;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact fun i h=>a.shape.seed (ih (m:=m) (by omega)) i (by omega)

theorem Task.fixed (a : Task) : a.stream a.loop=a.loop := by
  funext i
  have z := a.lag
  have h : Same i (a.tower i) a.loop :=
    fun k e=>(a.stable (n:=k+1) (m:=i) e _ (by omega)).symm
  exact (a.shape.seed h i (by omega)).symm

theorem Slot.rounds (g : Slot x t j a.loop r) (k : Nat) :
    let d := t+a.span*k
    let i := j+2*↑a.pairs*↑k
    Slot x d i a.loop (a.state r k) ∧ a.Trace x d i (a.state r k) := by
  have h (k : Nat) :
      Slot x (t+a.span*k) (j+2*↑a.pairs*↑k) a.loop (a.state r k) := by
    induction k with
    | zero => simpa [Task.state] using g
    | succ k ih =>
      rw [←a.fixed] at ih
      rw [Task.state,Nat.mul_succ,Int.natCast_succ,Int.mul_add,Int.mul_one,
        ←Nat.add_assoc,←Int.add_assoc]
      exact ih.task.2
  have f := h k
  refine ⟨f,?_⟩
  rw [←a.fixed] at f
  exact f.task.1

theorem Slot.tail (g : Slot x t 0 a.loop r) : Regular x (t+a.span) := by
  have f := a.shape.timing a.loop
  have u : skip t (history x 0)=a.loop := funext g.stream
  rw [a.fixed,←u] at f
  obtain ⟨i,j,h,e,w⟩ := delayedPeriod a.lag f
  refine ⟨2*i,2*(j-i),by omega,by omega,?_⟩
  intro v d
  have y := grows w ((-v).toNat/2) (by omega)
  rw [←recover x (v-_) (by omega),←recover x v (by omega)]
  unfold tape
  dsimp only
  rw [show (-(v-↑(2*(j-i):Nat))).toNat/2=(-v).toNat/2-i+j by omega,←y,
    show (-(v-↑(2*(j-i):Nat))).toNat%2=(-v).toNat%2 by omega]

theorem Task.continuous (a : Task) (r : Reg) :
    let y := plant a.loop r
    Pulse.Blank y 16 ∧ Regular y a.span ∧
    ∀k,a.Trace y (a.span*k) (2*↑a.pairs*↑k) (a.state r k) := by
  have g := initial a.loop r
  refine ⟨(literal _ _).2.2.2.2,by simpa only [Nat.zero_add] using g.tail,?_⟩
  intro k
  simpa only [Nat.zero_add,Int.zero_add] using (g.rounds k).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
