import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCrossRun

/-! Run any finite nonempty block of synchronized blocks indefinitely. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 6900

def turns (s : Blocks) : Nat → Stream
  | 0 => fun _=>zero
  | n+1 => compile s (turns s n)
def periodic (s : Blocks) : Stream := fun i=>turns s (i+1) i
def iteration (s : Blocks) (r : Reg) : Nat → Reg
  | 0 => r
  | n+1 => output s (iteration s r n)

variable {x : Row} {t : Nat} {j : Int} {r : Reg} {s : Blocks} {n m : Nat}

theorem convergence (l : s≠[]) (e : n≤m) : Same n (turns s n) (turns s m) := by
  have z := List.length_pos_iff.mpr l
  induction n generalizing m with
  | zero => intro i h;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact fun i h=>(shape s).seed (ih (m:=m) (by omega)) i (by omega)

theorem repeatEq (l : s≠[]) : compile s (periodic s)=periodic s := by
  funext i
  have z := List.length_pos_iff.mpr l
  have a : Same i (turns s i) (periodic s) :=
    fun k e=>(convergence l (n:=k+1) (m:=i) e _ (by omega)).symm
  exact ((shape s).seed a i (by omega)).symm

theorem blocks (g : Slot x t j (periodic s) r) (l : s≠[]) (k : Nat) :
    let a := t+240*s.length*k
    let b := j+116*↑s.length*↑k
    Slot x a b (periodic s) (iteration s r k) ∧ Records x a b s (iteration s r k) := by
  have h (k : Nat) :
      Slot x (t+240*s.length*k) (j+116*↑s.length*↑k) (periodic s) (iteration s r k) := by
    induction k with
    | zero => simpa [iteration] using g
    | succ k ih =>
      rw [←repeatEq l] at ih
      rw [iteration,Nat.mul_succ,Int.natCast_succ,Int.mul_add,Int.mul_one,
        ←Nat.add_assoc,←Int.add_assoc]
      exact program ih
  have f := h k
  refine ⟨f,?_⟩
  rw [←repeatEq l] at f
  exact records f

theorem background (g : Slot x t 0 (periodic s) r) (l : s≠[]) :
    Regular x (t+240*s.length) := by
  have f := (shape s).timing (periodic s)
  have u : skip t (history x 0)=periodic s := funext g.stream
  rw [repeatEq l,←u] at f
  have z : 58*s.length<240*s.length := by have := List.length_pos_iff.mpr l;omega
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
    let y := plant (periodic s) r
    Pulse.Blank y 16 ∧ Regular y (240*s.length) ∧
    ∀k,Records y (240*s.length*k) (116*↑s.length*↑k) s (iteration s r k) := by
  have g := initial (periodic s) r
  refine ⟨(literal _ _).2.2.2.2,by simpa only [Nat.zero_add] using background g l,?_⟩
  intro k
  simpa only [Nat.zero_add,Int.zero_add] using (blocks g l k).2

open Carrier (ray)
open Ruler (frame)

theorem linked {t : Nat} {p : Int} {b : Bool} {s : Blocks} {l : Bool}
    (h : Live x n t p b ⟨periodic s,l⟩) (a : s≠[]) (k : Nat) :
    let y := 240*s.length*k
    let j := 116*(s.length:Int)*↑k
    Regular x (n+240*s.length) ∧
    Records x (n+y) j s (iteration s ⟨l,!b⟩ k) ∧
    read x (n+y) j=iteration s ⟨l,!b⟩ k ∧
    ∀d,let u := Rule30.run (Guard.trial x t p d) (n+y-t);
        (⟨u (j+8-↑(n+y:Nat)),u (j+16-↑(n+y:Nat))⟩:Reg)=iteration s ⟨l,!d⟩ k := by
  obtain ⟨w,z⟩ := blocks h.original (s:=s) a k
  simp only [Int.zero_add] at w z
  refine ⟨background h.original a,z,w.readout,?_⟩
  intro d
  have e := (blocks (h.causal d) (s:=s) a k).1.readout
  simp only [Nat.zero_add,Int.zero_add] at e
  have f (i : Int) : ray (trial x t p d n) (240*s.length*k) i=
      Rule30.run (Guard.trial x t p d) (n+240*s.length*k-t) (i-↑(n+240*s.length*k:Nat)) := by
    rw [ray,trial,Guard.probe,frame,←run_add,
      show n-t+240*s.length*k=n+240*s.length*k-t by have := h.before;omega]
    congr 1
    omega
  rw [read,f,f] at e
  exact e

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
