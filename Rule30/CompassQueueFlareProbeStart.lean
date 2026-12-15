import Rule30.CompassQueueFlareProbe

/-! Sample any moving continuation at a prescribed time. The
inverse calculation never needs its future value at the tap. -/
namespace Rule30.ForwardLoom.Switch.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open Toggle (atSite)

variable (w : Tape) (x : Row) (t : Nat)

def due (w : Tape) (t : Nat) := t+15+duration w.length
def prior := repair x t (pin w-1) (prompt w (run x t))
def board := Toggle.join (prior w x t) (due w t)
def sampleRow (w : Tape) (x : Row) := Toggle.join (prompt w x) (due w 0)
def site0 (w : Tape) (t : Nat) : Int := 8-143*(↑(due w t)+1)-143+(39*↑(due w t))%143

theorem restored :
    run (prior w x t) t=prompt w (run x t) ∧
      ∀ u≤t, ∀ i>pin w-1-↑t+↑u, run (prior w x t) u i=run x u i := by
  apply restore
  intro i hi
  exact high _ _ _ (by omega)

theorem dummy (y : Row) : prior w x (t+1)=repair x (t+1) (pin w-1) (prompt w y) := by
  have g : ∀ i≤pin w-1, prompt w (run x (t+1)) i=prompt w y i :=
    fun i hi => low _ _ _ _ (by omega)
  rw [prior,repair,repair,Key.identical g]

theorem kept (u : Nat) (i : Int) (l : pin w-↑t+↑u≤i) :
    run (board w x t) u i=run x u i := by
  induction u generalizing i with
  | zero =>
    rw [board,Toggle.above _ _ _ _ (by
      dsimp [due,Toggle.ray];dsimp [pin,contact,atSite,site] at l;omega)]
    exact (restored w x t).2 0 (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem western : Base (board w x t) (site0 w t) 124 := by
  intro i hi
  rw [board,Toggle.join,if_pos (by unfold Toggle.ray;unfold site0 at hi;omega),
    Toggle.below _ _ (by unfold site0 at hi;omega),Toggle.plain]
  apply same
  unfold site0
  omega

theorem wall : Base (board w x t) (site0 w t-77) 47 := by
  intro i hi
  rw [western _ _ _ _ (by omega)]
  apply same
  omega

def loaded (w : Tape) (x : Row) := run (key (base w) x) 15

theorem movement : run (prior w x t) (t+15)=
    load (coast w.length) w (loaded w (run x t)) := by
  rw [run_add,(restored w x t).1,(advance ..).2];rfl

def Enough (w : Tape) (t : Nat) := t+3≤w.length

theorem safe (e : Enough w t) (s : Nat) (l : s<t+15) :
    Toggle.Clear (run (prior w x t) s) (due w t-s) := by
  have h := (advance w (run x t)).1
  have q : Packet (run (prior w x t) (t+15+78*w.length)) (coast w.length)
      (w.foldl act (value (run x t (pin w)))) := by
    rw [run_add,movement]
    exact finish h
  have p := q.1
  rw [show t+15+78*w.length=s+(t+15+78*w.length-s) by omega,run_add] at p
  intro i hi
  rw [Back.past p i (by unfold Enough at e;dsimp [atSite,site,coast];omega),Toggle.plain]
  apply same
  dsimp [due,duration,coast,atSite,site]
  omega

theorem contactRow (e : Enough w t) : run (board w x t) t=sampleRow w (run x t) := by
  rw [board,Toggle.countdown (by unfold due;omega) (fun u l => safe w x t e u (by omega)),
    (restored ..).1,show due w t-t=due w 0 by unfold due;omega];rfl

theorem transfer (e : Enough w t) : run (board w x t) (t+15)=planted w (loaded w (run x t)) := by
  rw [board,Toggle.countdown (by unfold due;omega) (safe w x t e),movement,
    show due w t-(t+15)=duration w.length by unfold due;omega];rfl

theorem dark (e : Enough w t) (s : Nat) (l : s<t+15) :
    ¬lit (run (board w x t) s) := by
  rw [board,Toggle.countdown (by unfold due;omega) (fun u g => safe w x t e u (by omega))]
  exact (safe w x t e s l).dark

end Rule30.ForwardLoom.Switch.Probe
