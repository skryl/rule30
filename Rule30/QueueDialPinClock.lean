import Rule30.CompassQueueFastBand
import Rule30.CompassPulseMask
import Rule30.CompassQueueBody

/-! A single one in a blank row supplies every tap. Neither the tap positions nor their polarities depend on the queue, table or input size. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def single : Row := fun i => decide (i=0)

theorem west (t : Nat) :
    frame single t (-2*↑t)=true ∧ ∀i : Int,i< -2*(t:Int) → frame single t i=false := by
  induction t with
  | zero =>
    rw [Ruler.origin];constructor
    · rfl
    intro i g
    exact decide_eq_false (by omega)
  | succ t ih =>
    constructor
    · rw [Pulse.update,ih.2 _ (by omega),ih.2 _ (by omega),
        show -2*↑(t+1:Nat)+2= -2*(t:Int) by omega,ih.1]
      rfl
    intro i g
    rw [Pulse.update,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem east (t : Nat) : ∀i≥0,frame single t i=single i := by
  induction t with
  | zero => rw [Ruler.origin];intros;rfl
  | succ t ih =>
    intro i g
    rw [Pulse.update,ih i g,ih _ (by omega),ih _ (by omega)]
    simp [single,show i+1≠0 by omega,show i+2≠0 by omega]

def clock : Clock where
  x := single
  P := 1
  E := 0
  d := 0
  B j := 2*2^j
  H := east 1
  L j := by
    have g := Nat.two_pow_pos j
    rw [Nat.one_mul,show (0:Int)-↑(2*2^j:Nat)= -2*↑(2^j:Nat) by omega,(west _).1]
    simp [single];omega

theorem stored (w : Word) (i : Int) (l : i< -2*↑(body w) ∨ 0<i) :
    frame single (body w) i=false := by
  rcases l with g|g
  · exact (west _).2 i g
  rw [east _ i (by omega),single,decide_eq_false (by omega)]

theorem base (j : Nat) : clock.tap j<0 ∧ clock.x (clock.tap j)=false := by
  have a := (clock.change j).1
  have h : clock.tap j<0 := by
    apply Int.lt_of_not_ge
    exact fun z => a (clock.fixed _ _ z)
  exact ⟨h,decide_eq_false (by omega)⟩

theorem visible (j k : Nat) :
    frame single (2^j*k) (clock.tap j)=decide (k%2=1) := by
  have f := clock.stride 0 j k
  rw [Nat.zero_add,clock.zero,(base j).2,Bool.false_xor,Clock.row,
    show clock.P=1 from rfl,Nat.one_mul] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
