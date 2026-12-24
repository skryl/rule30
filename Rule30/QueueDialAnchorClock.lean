import Rule30.QueueDialAnchorSeed

/-! The translated triple gives a clock for every input. The western
edge always supplies a witness for the dyadic depth search. The
observer does not perform this search. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable (w : Word)

theorem frontier (t : Nat) :
    frame (seed w) t (-↑(span w)-2*↑t)=true ∧
    ∀i : Int,i< -↑(span w)-2*↑t → frame (seed w) t i=false := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    have := length w
    constructor
    · simp [raw]
    intro i h;rw [raw,decide_eq_false (by omega)]
  | succ t ih =>
    constructor
    · rw [Pulse.update,ih.2 _ (by omega),ih.2 _ (by omega),
        show -↑(span w)-2*↑(t+1:Nat)+2= -↑(span w)-2*(t:Int) by omega,ih.1]
      rfl
    intro i h
    rw [Pulse.update,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

def clock : Fast.Clock where
  x := seed w
  d := 0
  P := 1
  E := 0
  B i := span w+2*2^i
  H i g := by
    have := length w
    rw [Pulse.update,Ruler.origin,raw w (i+1),raw w (i+2),
      decide_eq_false (by omega),decide_eq_false (by omega)]
    simp
  L i := by
    have := length w
    have := Nat.two_pow_pos i
    rw [Nat.one_mul,show (0:Int)-↑(span w+2*2^i:Nat)= -↑(span w)-2*↑(2^i:Nat) by omega,
      (frontier _ _).1,raw,decide_eq_false (by omega)]
    decide

def depth (i : Nat) := (clock w).distance i

theorem whereAt (i : Nat) : (clock w).tap i= -↑(depth w i) := by
  rw [Fast.Clock.tap,show (clock w).d=0 from rfl,Int.zero_sub];rfl

theorem upper (i : Nat) : depth w i≤span w+2*2^i :=
  (Odometer.first_spec ((clock w).delta i) ((clock w).B i)).1

theorem ordered {i j : Nat} (h : i<j) : depth w i<depth w j := by
  have g := (clock w).decreasing h
  rw [whereAt,whereAt] at g;omega

theorem timing (a i k : Nat) (g : a=2^i*(2*k+1)) (r : Nat) :
    Rightmost (frame (frame (seed w) a) r) (frame (seed w) r) (-↑(depth w i)) := by
  have h := Cursor.detect (clock w) i k 0
  rw [Nat.zero_add,(clock w).zero,Fast.Clock.row,show (clock w).P=1 from rfl,
    Nat.one_mul,whereAt,←g] at h
  exact Ruler.front h r

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
