import Rule30.PentaFoldMatch

/-! Close the hybrid system with the fixed stationary receiver.
Both Rule 30 rows have a single OR interface. The cue and the
delay lines are additional finite-state media. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

structure Net (T : Nat) where
  source : Stage T
  last : Bits
  receiver : Row

def initialNet (T : Nat) : Net T := ⟨begin T,fun _ => false,ground 0⟩

def lineStep (l : Line) (z : Rail.Trace) (x : Row) (y : Bits) : Bits := fun n =>
  let i := Rail.point n
  (if Rail.entry n ∧ z i=some (l.phase,8) then x i else false) || y (n+1)

def complete {T : Nat} (l : Line) (a : Stage T) (old : Net T) : Net T :=
  let y := lineStep l a.cue a.data old.last
  ⟨a,y,fun i => (decide (i=179) && y 0) || step old.receiver i⟩

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def next (old : Net (ticks p S)) :=
  complete (Lab.route p S) (advance p S s old.source) old

def net : Nat → Net (ticks p S)
  | 0 => initialNet _
  | t+1 => next p S s (net t)

def board : Film := fun t => (net p S s t).receiver
def returns := Rail.inject (Lab.route p S) (ideal p S s) Rail.all

theorem listStep (t : Nat) :
    lineStep (Lab.route p S) (model p S s (t+1)).cue (model p S s (t+1)).data
      (Rail.carry (returns p S s) t)=Rail.carry (returns p S s) (t+1) := by
  funext n
  simp only [model,lineStep,Rail.carry,returns,Rail.inject,Rail.all,Bool.and_true]

theorem track (h : Covers S) (t : Nat) :
    net p S s t=⟨model p S s t,Rail.carry (returns p S s) t,Rail.driven (returns p S s) t⟩ := by
  induction t with
  | zero =>
    rw [net,initialNet,initial]
    rfl
  | succ t ih =>
    rw [net,ih]
    simp only [next,complete,tick _ _ _ h,listStep]
    rfl

theorem data (h : Covers S) (t : Nat) : (net p S s t).source.data=ideal p S s t := by
  rw [track _ _ _ h];rfl

theorem equalsRing (h : Covers S) :
    board p S s=Rail.ring (Lab.route p S) (ideal p S s) Rail.all := by
  funext t
  rw [board,track _ _ _ h];rfl

theorem halt (h : Covers S) :
    alarm (board p S s) ↔ ∃k,Triad.output p s k=true := by
  rw [equalsRing _ _ _ h,Rail.signal _ (Lab.within p S)]
  have f := Lab.supplied (Tern.actual p S s)
  unfold Lab.bits at f
  unfold ideal
  rw [←Tern.detects h (Tern.actual p S s),←f]

end Rule30.Penta.Slant.Difference.Input.Fold
