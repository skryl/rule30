import Rule30.HiddenTileRegisterFeed

namespace Rule30.HiddenTile.Register
open Ruler (frame)
open Curtain (size port Printed pieces)
open Restart (Bits)

def Upper (x : Row) (k : Nat) (w : Bits) := ∃ y,
  Printed y (size w.length) (pieces k w) ∧ ∀ i≥lip k w.length, x i=y (i-23)

def pair (a b : Bool) : Nat := (if a then 1 else 0)+(if b then 2 else 0)
def drive (t : Nat) := pair (lane false t (-1)) (lane false t 0)
def generated (k : Nat) (w : Bits) := decide (k≤w.count true)

variable {x y : Row} {j i : Int} {k t : Nat} {w : Bits}

theorem above (h : ∀ i≥j, x i=y (i-23)) (t : Nat) (i : Int) (l : j≤i) :
    frame x t i=frame y t (i-23) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,h _ l]
  | succ t ih =>
    rw [HiddenTile.advance,HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega),
      show i+1-23=i-23+1 by omega,show i+2-23=i-23+2 by omega]

theorem Upper.feed (a : Upper x k w) (h : k≤w.count true+1) (l : t≤stage k w.length) :
    frame x t (lip k w.length)=lane false t (-1) ∧
    frame x t (lip k w.length+1)=
      (if t=stage k w.length then generated k w else lane false t 0) := by
  obtain ⟨y,p,r⟩ := a
  obtain ⟨_,_,f,_,_⟩ := dimensions k w
  obtain ⟨u,v,b⟩ := tally k w.length
  have n := near p (t:=t) (by omega)
  rw [above r _ _ (by omega),above r _ _ (by omega),
    show lip k w.length-23=port k w.length+1 by unfold lip port;omega,
    show lip k w.length+1-23=port k w.length+2 by unfold lip port;omega,n.1,n.2]
  refine ⟨rfl,?_⟩
  by_cases e : t=stage k w.length
  · rw [if_pos e,generated]
    by_cases g : k≤w.count true
    · rw [if_neg (by omega),decide_eq_true g]
      unfold lane clock
      rw [show t%17=9 by omega]
      rfl
    rw [if_pos (by omega),decide_eq_false g]
  rw [if_neg (by omega : t≠Pace.ticks (path k w)+9),if_neg e]

theorem Upper.clock (a : Upper x k w) (h : k≤w.count true+1) (l : t<stage k w.length) :
    Strip (frame x t) (lip k w.length) 2 (drive t) := by
  obtain ⟨f,g⟩ := a.feed h (t:=t) (by omega)
  rw [if_neg (by omega)] at g
  intro i hi
  rcases show i=0 ∨ i=1 by omega with e|e
  · rw [e,Int.natCast_zero,Int.add_zero,f,drive]
    cases lane false t (-1) <;> cases lane false t 0 <;> rfl
  rw [e,Int.natCast_one,g,drive]
  cases lane false t (-1) <;> cases lane false t 0 <;> rfl

theorem Upper.final (a : Upper x k w) (h : k≤w.count true+1) :
    run x (stage k w.length) (-1)=false ∧ run x (stage k w.length) 0=generated k w := by
  obtain ⟨f,g⟩ := a.feed h (t:=stage k w.length) (by omega)
  obtain ⟨u,_,b⟩ := tally k w.length
  rw [frame,show lip k w.length+↑(stage k w.length)= -1 by unfold lip;omega,
    lane,HiddenTile.clock,b] at f
  rw [frame,show lip k w.length+1+↑(stage k w.length)=0 by unfold lip;omega,
    if_pos rfl] at g
  exact ⟨f,g⟩

end Rule30.HiddenTile.Register
