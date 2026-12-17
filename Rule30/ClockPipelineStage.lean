import Rule30.ClockAlarmResult

/-!
A stage has a program controlled by the incoming bit and a second
program run after a reset. The reset gives an input-independent
start bit to the second part. Both parts add to the physical delay.
An equality at the comparison time produces the next literal bit.
-/
namespace Rule30.ClockPipeline
open ForwardLoom
open Weave (Script Block width offset score duration)
open ClockSelector (padding pad_table testBit)

structure Stage where
  selected : Script
  fixed : Script
  bound : Nat

namespace Stage

def total (c : Stage) (s : Bool) := score c.selected s+score c.fixed false
def Valid (c : Stage) (s : Bool) := c.bound≤c.total s
def answer (c : Stage) (s : Bool) := decide (c.total s=c.bound)

def base (c : Stage) := 2695+Weave.base c.selected+Weave.base c.fixed
def active (c : Stage) := Weave.closed c.selected++Weave.closed c.fixed

def index (c : Stage) : Fin 12 := ⟨(c.base+980+34*c.bound+313)%12,by omega⟩
def line (c : Stage) := c.active++padding c.index.val
def phase (c : Stage) := 17+offset c.line
def when (c : Stage) (i : Nat) :=
  c.base+Weave.time (padding c.index.val) false+34*i
def date (c : Stage) := c.when c.bound
def ticks (c : Stage) := c.date+313
def pin (c : Stage) (j : Int) := j+398+↑(width c.line)+957

theorem before_reset (c : Stage) (s : Bool) :
    Weave.state c.active s=false ∧ duration c.active s=c.base+34*c.total s := by
  obtain ⟨a,b⟩ := Weave.normalized c.selected s
  obtain ⟨d,e⟩ := Weave.normalized c.fixed false
  rw [active,Weave.state_add,duration,Weave.time_add,a,d,base,total]
  unfold duration at b e
  rw [show Weave.wait false=699 by rfl] at e
  exact ⟨rfl,by omega⟩

theorem reset (c : Stage) : c.ticks%12=0 := by
  have z := (pad_table c.index).2
  unfold ticks date when
  dsimp only [index] at z ⊢
  omega

theorem arrives (c : Stage) (s : Bool) :
    Weave.state c.line s=true ∧ duration c.line s=c.when (c.total s) := by
  obtain ⟨a,b⟩ := c.before_reset s
  rw [line,Weave.state_add,duration,Weave.time_add,a,(pad_table c.index).1,when]
  unfold duration at b
  exact ⟨rfl,by omega⟩

theorem aligned (c : Stage) (s : Bool) : (c.phase+c.when (c.total s))%34=28 := by
  have h := Weave.alignment c.line s
  rw [(c.arrives s).1,(c.arrives s).2] at h
  exact h

theorem even (c : Stage) : (c.phase+c.date)%2=0 := by
  have h := c.aligned false
  unfold date when at *
  omega

end Stage
end Rule30.ClockPipeline
