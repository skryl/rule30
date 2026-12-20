import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadProgram

/-! Run any finite nonempty block of synchronized gates indefinitely. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
set_option maxHeartbeats 2500000
set_option maxRecDepth 6900

def turns (s : Program) : Nat → Stream
  | 0 => fun _=>zero
  | n+1 => controls s (turns s n)
def repeatGates (s : Program) : Stream := fun i=>turns s (i+1) i
def iteration (s : Program) (r : Reg) : Nat → Reg
  | 0 => r
  | n+1 => runGates s (iteration s r n)

variable {x : Row} {t : Nat} {j : Int} {r : Reg} {s : Program} {n m : Nat}

theorem convergence (l : s≠[]) (e : n≤m) : Same n (turns s n) (turns s m) := by
  have z := List.length_pos_iff.mpr l
  induction n generalizing m with
  | zero => intro i h;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact fun i h=>(shape s).seed (ih (m:=m) (by omega)) i (by omega)

theorem repeatEq (l : s≠[]) : controls s (repeatGates s)=repeatGates s := by
  funext i
  have z := List.length_pos_iff.mpr l
  have a : Same i (turns s i) (repeatGates s) :=
    fun k e=>(convergence l (n:=k+1) (m:=i) e _ (by omega)).symm
  exact ((shape s).seed a i (by omega)).symm

theorem Slot.gates (g : Slot x t j (repeatGates s) r) (l : s≠[]) (k : Nat) :
    let a := t+84*s.length*k
    let b := j+36*↑s.length*↑k
    Slot x a b (repeatGates s) (iteration s r k) ∧ Shows x a b s (iteration s r k) := by
  have h (k : Nat) :
      Slot x (t+84*s.length*k) (j+36*↑s.length*↑k) (repeatGates s) (iteration s r k) := by
    induction k with
    | zero => simpa [iteration] using g
    | succ k ih =>
      rw [←repeatEq l] at ih
      rw [iteration,Nat.mul_succ,Int.natCast_succ,Int.mul_add,Int.mul_one,
        ←Nat.add_assoc,←Int.add_assoc]
      exact ih.program
  have f := h k
  refine ⟨f,?_⟩
  rw [←repeatEq l] at f
  exact f.shows

theorem Slot.background (g : Slot x t 0 (repeatGates s) r) (l : s≠[]) :
    Regular x (t+84*s.length) := by
  have f := (shape s).timing (repeatGates s)
  have u : skip t (history x 0)=repeatGates s := funext g.stream
  rw [repeatEq l,←u] at f
  have z : 18*s.length<84*s.length := by have := List.length_pos_iff.mpr l;omega
  obtain ⟨i,j,a,e,w⟩ := delayedPeriod z f
  refine ⟨2*i,2*(j-i),by omega,by omega,?_⟩
  intro v d
  have h := grows w ((-v).toNat/2) (by omega)
  rw [←recover x (v-_) (by omega),←recover x v (by omega)]
  unfold tape
  dsimp only
  rw [show (-(v-↑(2*(j-i):Nat))).toNat/2=(-v).toNat/2-i+j by omega,←h,
    show (-(v-↑(2*(j-i):Nat))).toNat%2=(-v).toNat%2 by omega]

theorem repeated (l : s≠[]) (r : Reg) :
    let y := plant (repeatGates s) r
    Pulse.Blank y 16 ∧ Regular y (84*s.length) ∧
    ∀k,Shows y (84*s.length*k) (36*↑s.length*↑k) s (iteration s r k) := by
  have g := initial (repeatGates s) r
  refine ⟨(literal _ _).2.2.2.2,by simpa only [Nat.zero_add] using g.background l,?_⟩
  intro k
  simpa only [Nat.zero_add,Int.zero_add] using (g.gates l k).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
