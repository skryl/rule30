import Rule30.FlarePinVeto

/-! Reverse the polarity at the actual appointment using Rule 30.
The old site and all eastern rays are retained, and one tick later
the cell immediately west carries the complemented value. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m : Nat}

def place (t : Nat) := Pin.place (t+1)+1
def shift (t : Nat) (i : Int) := place t-i
def due (t : Nat) := Pin.due (t+1)
def connect (x : Row) (t : Nat) (i : Int) :=
  Pin.connect (Pin.install x t i) (t+1) (i-1)

theorem amount (t : Nat) : due t=t+2*(place t).toNat-4 := by
  unfold due place Pin.due Pin.place
  omega

theorem geometry (t : Nat) (i : Int) :
    Pin.shift (t+1) (i-1)=shift t i := by unfold shift place Pin.shift;omega

theorem retained (x : Row) (t : Nat) (i : Int) (u : Nat) (j : Int)
    (l : i-↑t-2≤j-↑u) :
    run (connect x t i) u (j+shift t i)=run (Pin.install x t i) u j := by
  rw [connect,←geometry]
  exact Pin.original _ _ _ _ _ (by omega)

theorem original (x : Row) (t : Nat) (i : Int) (u : Nat) (j : Int)
    (l : i-↑t≤j-↑u) :
    run (connect x t i) u (j+shift t i)=run x u j := by
  rw [retained _ _ _ _ _ (by omega),Pin.rays _ _ _ _ _ (by omega)]

theorem reads (x : Row) (t : Nat) (i : Int) :
    run (connect x t i) t (place t)=run x t i := by
  have g := original x t i t i (by omega)
  rwa [show i+shift t i=place t by unfold shift;omega] at g

theorem pair (x : Row) (t : Nat) (i : Int) :
    run (Pin.install x t i) t (i-2)=true ∧ run (Pin.install x t i) t (i-1)=false := by
  rw [Pin.priorAt _ _ _ _ (by omega),Pin.priorAt _ _ _ _ (by omega),
    Pin.template,Pin.template,if_neg (by omega),if_neg (by omega),
    show i-2-(i-9)=7 by omega,show i-1-(i-9)=8 by omega]
  decide

theorem control (x : Row) (t : Nat) (i : Int) :
    run (connect x t i) t (place t-2)=true ∧ run (connect x t i) t (place t-1)=false := by
  have g := retained x t i t (i-2) (by omega)
  have h := retained x t i t (i-1) (by omega)
  rw [show i-2+shift t i=place t-2 by unfold shift;omega] at g
  rw [show i-1+shift t i=place t-1 by unfold shift;omega] at h
  rw [g,h]
  exact pair ..

theorem inverted (x : Row) (t : Nat) (i : Int) :
    run (Pin.install x t i) (t+1) (i-1)=(!run x t i) := by
  rw [run,Rule30.step,localRule,show i-1-1=i-2 by omega,Int.sub_add_cancel,
    (pair x t i).1,(pair x t i).2,Pin.rays _ _ _ _ _ (by omega)]
  simp

theorem physical (x : Row) (t : Nat) (i : Int) :
    run (connect x t i) (t+1) (place t-1)=(!run x t i) := by
  rw [connect,place,Int.add_sub_cancel,Pin.reads,inverted]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
