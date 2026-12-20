import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomBoard

/-!
An arbitrary startup before an infinite command stream still has an
ultimately periodic west. A history with n startup ticks needs n+T
pair samples to determine its entire controlling history. This also
proves the period property for a source-driven row before launch.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
open Commands (Op)
set_option maxHeartbeats 2600000
set_option maxRecDepth 5700

def history (x : Row) (j : Int) : Stream := fun t=>port x t j
def Regular (x : Row) (N : Nat) :=
  ∃d k:Nat,0<k ∧ d+k≤2*4^N ∧ ∀i:Int,i≤ -(d:Int) → x (i-↑k)=x i

variable {s : Code} {p q : Stream} {m n t : Nat} {x : Row}

theorem gradient (x : Row) (j : Int) : D (history x (j+2))=history x j := by
  have c : ∀p q:Op,controller p (advance p q)=q := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    revert a b c d
    decide +kernel
  funext u
  rw [D,history,history,history,portStep,c]

theorem gradient_n (x : Row) (k : Nat) : lower k (history x 0)=history x (-(2*↑k)) := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    rw [lower,ih,show -(2*(k:Int))= -(2*↑(k+1:Nat))+2 by omega,gradient]

theorem recover (x : Row) (i : Int) (l : i≤0) : tape (history x 0) i=x i := by
  unfold tape
  dsimp only
  rw [gradient_n]
  by_cases e : (-i).toNat%2=0
  · rw [if_pos e,history,port]
    dsimp only [ray,Rule30.run]
    congr 1
    omega
  rw [if_neg e,history,port]
  dsimp only [ray,Rule30.run]
  congr 1
  omega

theorem resumed (g : m<n)
    (a : skip n (skip t p)=lower m (skip t p))
    (b : skip n (skip t q)=lower m (skip t q))
    (h : Same (t+n) p q) : p=q := by
  have f : Same n (skip t p) (skip t q) := fun i l=>h (t+i) (by omega)
  have r := determined g a b f
  funext i
  by_cases l : i<t
  · exact h i (by omega)
  have k := congrFun r (i-t)
  rwa [skip,skip,show t+(i-t)=i by omega] at k

theorem delayedPeriod (g : m<n) (a : skip n (skip t p)=lower m (skip t p)) :
    ∃i j:Nat,i<j ∧ j≤4^(t+n) ∧ lower i p=lower j p := by
  obtain ⟨i,j,l,r,z⟩ := Cascade.duplicate (4^(t+n)) (fun k=>stamp (lower k p) (t+n))
    (fun _=>stamp_bound _ _)
  refine ⟨i,j,l,r,resumed g ?_ ?_ (stamp_same z)⟩
  · rw [skip_lower t];exact continuation a i
  · rw [skip_lower t];exact continuation a j

theorem preperiod (z : s≠[]) (h : Sends x t 0 (loop s)) : Regular x (t+ticks s) := by
  have f := skip_block s (loop s)
  have u : skip t (history x 0)=loop s := funext h
  rw [fixed z,←u] at f
  have l : 3*s.length<ticks s := by
    have := List.length_pos_iff.mpr z
    rw [(cost s).2];omega
  obtain ⟨i,j,a,e,r⟩ := delayedPeriod l f
  refine ⟨2*i,2*(j-i),by omega,by omega,?_⟩
  intro v d
  have w := grows r ((-v).toNat/2) (by omega)
  rw [←recover x (v-_) (by omega),←recover x v (by omega)]
  unfold tape
  dsimp only
  rw [show (-(v-↑(2*(j-i):Nat))).toNat/2=(-v).toNat/2-i+j by omega,←w,
    show (-(v-↑(2*(j-i):Nat))).toNat%2=(-v).toNat%2 by omega]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
