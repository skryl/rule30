import Rule30.WatchHeadCanalFerryReport

/-! Every intermediate register is causal. The bit on the
westbound ray at each stage determines the same oscillator,
even if the entire higher suffix is replaced. -/
namespace Rule30.Cable.Ferry
open Dual.Guard (Pass)
set_option maxRecDepth 4500

variable {k i t r : Nat} {m : Int} {x y z : Row}

theorem Ready.down (h : Ready y m k) (l : i≤k) : Ready y m i :=
  fun j a b => h j (by omega) b

theorem Ready.after (h : Ready y m k) (l : i≤k) :
    Ready (run y (11*i)) (m-3*↑i) (k-i) := by
  induction i with
  | zero => simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.sub_zero,Nat.mul_zero,run]
      using h
  | succ i ih =>
    have f := ih (by omega)
    rw [show k-i=k-(i+1)+1 by omega] at f
    rw [show 11*(i+1)=11*i+11 by omega,run_add,show m-3*↑(i+1:Nat)=m-3*↑i-3 by omega]
    exact f.step

def atStage (t k r i : Nat) := port t k r-3*↑i

theorem stage (l : i≤k) (h : Below x (pad t k r) (port t k r))
    (q : Transit x (port t k r) i z) :
    Below z (run (pad t k r) (11*i)) (atStage t k r i) ∧
    z (atStage t k r i)=x (port t k r) :=
  (q.arrives ((ready t k r).down l) h).2

theorem endStage (l : i≤k)
    (h : Below x (run (pad t k r) (11*i)) (atStage t k r i))
    (q : Transit x (atStage t k r i) (k-i) z) :
    Pass t z (4+r) (x (atStage t k r i)) := by
  have a : Ready (run (pad t k r) (11*i)) (atStage t k r i) (k-i) :=
    (ready t k r).after l
  obtain ⟨u,v⟩ := q.exit a h
  have e : atStage t k r i-3*↑(k-i)-4=target t r := by unfold atStage port;omega
  rw [e,←run_add,show 11*i+duration (k-i)=duration k by unfold duration;omega,(formed ..).1] at u
  rw [e] at v
  have g := released (t:=t) (r:=r) (x:=run z 4)
    (fun j s => (u j s).trans (by rw [goal,if_pos s]))
  rw [v] at g
  unfold Pass
  rw [run_add]
  exact g

theorem stagePass (l : i≤k) (h : Below x (run (pad t k r) (11*i)) (atStage t k r i)) :
    Pass t x (duration (k-i)+r) (x (atStage t k r i)) := by
  have g := endStage l h (natural x (atStage t k r i) (k-i))
  unfold Pass duration
  rw [Nat.add_assoc,run_add]
  exact g

end Rule30.Cable.Ferry
