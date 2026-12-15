import Rule30.CompassBellCrestTempoFieldCarryChoralReach

/-! Place all 7514 compensation ticks before the occupied reader.
The physical return and both Queues keep their original duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile.Fir (view)
open Rule30.HiddenTile.Pine (tone)
open Rule30.HiddenTile.Pine.Stream (putSame)
open Routing.Op (Pins LeftEq)

def prime (y : Row) := thread tone 0 7514 (view y 7514)
def cover (b : Bool) (y : Row) := prime (Recur.load b y)
def depart (x : Row) := view (run x 7514) (-7514)

variable {x y : Row} {i j : Int} {b : Bool} {k : Nat}

theorem same (p : Nat → Bool) (n : Nat) (l : i<j)
    (h : ∀a,i+↑n≤a → a<j-↑n → x a=y a) :
    thread p j n x i=thread p j n y i := by
  induction n generalizing x y with
  | zero => rw [thread,thread];exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [thread,thread]
    apply ih
    intro a _ _
    exact putSame (fun r _ _ => h _ (by omega) (by omega))

theorem preserve (h : Pins x k y) :
    Pins (cover b x) (17881+k) (cover b y) := by
  intro i l u
  rw [cover,cover,prime,prime]
  apply same _ _ u
  intro j _ _
  rw [view,view]
  exact Recur.preserve (b:=b) h (7514+j) (by omega) (by omega)

theorem primed (h : LeftEq x (prime y)) :
    LeftEq (depart x) y ∧ depart x 0=x 0 ∧ Has (depart x) 0 (slow (x 0)) := by
  have f : Has x 0 (startLine (x 0)) := by
    constructor
    · intro i l
      change i<1 at l
      rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
      cases x 0 <;> rfl
    simp [startLine]
  obtain ⟨l,u⟩ := drive tone 7514 h f
  rw [show 7514=17*442 by rfl,series,←slow] at u
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [depart,view,l _ (by omega),view,show 7514+(-7514+i)=i by omega]
  · have p := (u.1 0 (by have g := (checked (x 0)).1;omega)).trans (checked (x 0)).2
    exact p
  constructor
  · intro i a
    rw [depart,view,Int.zero_add]
    exact u.1 i a
  intro a
  rw [depart,view,view,Int.zero_add,←Int.add_assoc]
  exact u.2 a

theorem emitted (h : LeftEq x (cover b y)) :
    Recur.Guard (Recur.out x) y (Recur.result (x 0) b) := by
  have e := primed h
  have p := transmitted e.1
  rw [e.2.1] at p
  have q : exitAt (depart x)=Recur.out x := by
    funext i
    rw [exitAt,depart,Recur.out,Rule30.HiddenTile.Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rwa [q] at p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
