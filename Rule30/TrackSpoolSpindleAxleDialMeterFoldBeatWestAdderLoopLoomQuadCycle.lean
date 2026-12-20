import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadRun

/-!
Repeat an arbitrary nonempty command block on a single row.
The program stream has no access to any register values.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000

def tower (s : Script) : Nat → Stream
  | 0 => fun _=>zero
  | n+1 => program s (tower s n)
def cycle (s : Script) : Stream := fun i=>tower s (i+1) i
def orbit (s : Script) (r : Reg) : Nat → Reg
  | 0 => r
  | n+1 => execute s (orbit s r n)

variable {x : Row} {t : Nat} {j : Int} {r : Reg} {s : Script} {n m : Nat}

theorem stable (l : s≠[]) (e : n≤m) : Same n (tower s n) (tower s m) := by
  have z := List.length_pos_iff.mpr l
  induction n generalizing m with
  | zero => intro i h;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact fun i h=>forced (ih (m:=m) (by omega)) s i (by omega)

theorem fixed (l : s≠[]) : program s (cycle s)=cycle s := by
  funext i
  have z := List.length_pos_iff.mpr l
  have a : Same i (tower s i) (cycle s) :=
    fun k e=>(stable l (n:=k+1) (m:=i) e _ (by omega)).symm
  exact (forced a s i (by omega)).symm

theorem Slot.forever (g : Slot x t j (cycle s) r) (l : s≠[]) (k : Nat) :
    let a := t+14*s.length*k
    let b := j+6*↑s.length*↑k
    Slot x a b (cycle s) (orbit s r k) ∧ Trace x a b (orbit s r k) s := by
  have h (k : Nat) : Slot x (t+14*s.length*k) (j+6*↑s.length*↑k) (cycle s) (orbit s r k) := by
    induction k with
    | zero => simpa [orbit] using g
    | succ k ih =>
      rw [←fixed l] at ih
      rw [orbit,Nat.mul_succ,Int.natCast_succ,Int.mul_add,Int.mul_one,
        ←Nat.add_assoc,←Int.add_assoc]
      exact ih.execute
  have f := h k
  refine ⟨f,?_⟩
  rw [←fixed l] at f
  exact f.trace

theorem Slot.regular (g : Slot x t 0 (cycle s) r) (l : s≠[]) :
    Regular x (t+14*s.length) := by
  have f := shift s (cycle s)
  have u : skip t (history x 0)=cycle s := funext g.stream
  rw [fixed l,←u] at f
  have z : 3*s.length<14*s.length := by have := List.length_pos_iff.mpr l;omega
  obtain ⟨i,j,a,e,w⟩ := delayedPeriod z f
  refine ⟨2*i,2*(j-i),by omega,by omega,?_⟩
  intro v d
  have h := grows w ((-v).toNat/2) (by omega)
  rw [←recover x (v-_) (by omega),←recover x v (by omega)]
  unfold tape
  dsimp only
  rw [show (-(v-↑(2*(j-i):Nat))).toNat/2=(-v).toNat/2-i+j by omega,←h,
    show (-(v-↑(2*(j-i):Nat))).toNat%2=(-v).toNat%2 by omega]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
