import Rule30.TwoFiveGuarded

/-! One tick copies a guarded bit one physical site west. Each
compensation cell consumes two rays and preserves the whole tape. -/
namespace Rule30.Two.Feedback.Five.Guarded
open Rotor.Front (shift)
open Routing Routing.Op

private def copy : Op := ⟨1,2,0,1⟩

private theorem safe : copy.Safe := by constructor <;> decide +kernel

private theorem through {x y : Row} (a : LeftEq x (copy.load y)) (g : x 1=true) :
    LeftEq (after x 1 2) y ∧ after x 1 2 0=x 0 ∧ after x 1 2 1=true := by
  obtain ⟨r,l⟩ := readied safe a
  have p : x (-2)=false := (r 0 (by decide)).symm
  have q : x (-1)=false := (r 1 (by decide)).symm
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have e := l i hi
    change Rule30.run x 1 (i+1-2)=_ at e
    rw [after,shift,Ruler.frame,show i+ -↑(2:Nat)+↑(1:Nat)=i+1-2 by omega,e]
  · change localRule (x (-2)) (x (-1)) (x 0)=_
    rw [p,q];cases x 0 <;> decide
  change localRule (x (-1)) (x 0) (x 1)=true
  rw [q,g];cases x 0 <;> decide

def west : Tile where
  ticks := 1
  cells := 2
  pos := by decide
  act := id
  make := copy.load
  Observed _ := True
  preserve := Routing.Op.preserve safe
  send a g := ⟨trivial,through a g⟩

def delay (n : Nat) := List.replicate n west

theorem delay.ticks (n : Nat) : Guarded.ticks (delay n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [delay,List.replicate_succ,Guarded.ticks,←delay,ih]
    change 1+n=n+1
    omega

theorem delay.cells (n : Nat) : Guarded.cells (delay n)=2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [delay,List.replicate_succ,Guarded.cells,←delay,ih]
    change 2+2*n=2*(n+1)
    omega

theorem delay.compute (n : Nat) (q : Bool) : Guarded.compute (delay n) q=q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [delay,List.replicate_succ,Guarded.compute,←delay]
    exact ih

end Rule30.Two.Feedback.Five.Guarded
