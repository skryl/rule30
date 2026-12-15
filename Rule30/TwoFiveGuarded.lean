import Rule30.RoutingTape
import Rule30.FrontRepeat

/-! Physical composition of operations on one bit and the true
guard immediately to its right. The lower program never uses that
bit. The observation in a tile can specify any intermediate sites. -/
namespace Rule30.Two.Feedback.Five.Guarded
open Rotor.Front (shift move)
open Ruler (frame)
open Routing.Op (LeftEq Pins)

structure Tile where
  ticks : Nat
  cells : Nat
  pos : 0<cells
  act : Bool → Bool
  make : Row → Row
  Observed : Row → Prop
  preserve : ∀ {x y : Row} {k : Nat}, Pins x k y → Pins (make x) (cells+k) (make y)
  send : ∀ {x y : Row}, LeftEq x (make y) → x 1=true →
    let z := shift (frame x ticks) (-(cells:Int))
    Observed x ∧ LeftEq z y ∧ z 0=act (x 0) ∧ z 1=true

def after (x : Row) (t c : Nat) := shift (frame x t) (-(c:Int))

def Tile.exit (d : Tile) (x : Row) := after x d.ticks d.cells

theorem after_after (x : Row) (t c u w : Nat) :
    after (after x t c) u w=after x (t+u) (c+w) := by
  funext i
  rw [after,after,after,move,Ruler.add,shift,shift,shift]
  congr 1
  omega

def compile : List Tile → Row → Row
  | [],y => y
  | d::ds,y => d.make (compile ds y)

def cells : List Tile → Nat
  | [] => 0
  | d::ds => d.cells+cells ds

def ticks : List Tile → Nat
  | [] => 0
  | d::ds => d.ticks+ticks ds

def compute : List Tile → Bool → Bool
  | [],b => b
  | d::ds,b => compute ds (d.act b)

def Valid (x : Row) : List Tile → Prop
  | [] => True
  | d::ds => d.Observed x ∧ d.exit x 0=d.act (x 0) ∧
      d.exit x 1=true ∧ Valid (d.exit x) ds

theorem go {x y : Row} (ds : List Tile) (a : LeftEq x (compile ds y)) (g : x 1=true) :
    let z := after x (ticks ds) (cells ds)
    Valid x ds ∧ LeftEq z y ∧ z 0=compute ds (x 0) ∧ z 1=true := by
  induction ds generalizing x with
  | nil =>
    have e : after x 0 0=x := by funext i;simp [after,shift,Ruler.origin]
    simp only [Valid,ticks,cells,compute,e,compile] at *
    exact ⟨trivial,a,trivial,g⟩
  | cons d ds ih =>
    rw [compile] at a
    obtain ⟨f,l,b,h⟩ := d.send a g
    obtain ⟨v,m,c,u⟩ := ih (x:=d.exit x) l h
    dsimp only
    rw [ticks,cells,←after_after]
    change d.exit x 0=_ at b
    rw [compute,←b]
    exact ⟨⟨f,b,h,v⟩,m,c,u⟩

theorem compile.preserve (ds : List Tile) {x y : Row} {k : Nat} (p : Pins x k y) :
    Pins (compile ds x) (cells ds+k) (compile ds y) := by
  induction ds with
  | nil => simpa [compile,cells] using p
  | cons d ds ih =>
    rw [compile,compile,cells,Nat.add_assoc]
    exact d.preserve ih

/-- Every nonempty finite composition provides the same contract. -/
def block (d : Tile) (ds : List Tile) : Tile where
  ticks := ticks (d::ds)
  cells := cells (d::ds)
  pos := by rw [cells];have := d.pos;omega
  act := compute (d::ds)
  make := compile (d::ds)
  Observed x := Valid x (d::ds)
  preserve := compile.preserve _
  send := go _

/-- A finite run can ignore all lower material beyond its width. -/
theorem truncated {x : Row} (ds : List Tile) (y : Row)
    (a : Pins x (cells ds) (compile ds y)) (g : x 1=true) :
    after x (ticks ds) (cells ds) 0=compute ds (x 0) ∧
    after x (ticks ds) (cells ds) 1=true := by
  induction ds generalizing x with
  | nil => simp [Valid,ticks,cells,compute,after,Ruler.origin,shift,g]
  | cons d ds ih =>
    let z : Row := fun i => if i<0 then compile (d::ds) y i else x i
    have l : LeftEq z (d.make (compile ds y)) := fun i hi => if_pos hi
    have same (i : Int) (lo : -(↑(cells (d::ds)):Int)≤i) : x i=z i := by
      unfold z
      split
      · exact a _ lo (by assumption)
      rfl
    have q : z 1=true := (same _ (by omega)).symm.trans g
    obtain ⟨_,m,b,h⟩ := d.send l q
    have out (i : Int) (lo : -(↑(cells ds):Int)≤i) : d.exit x i=d.exit z i :=
      Ruler.same same _ _ (by rw [cells];omega)
    have rest : Pins (d.exit x) (cells ds) (compile ds y) :=
      fun i lo hi => (out i lo).trans (m i hi)
    have guard : d.exit x 1=true := (out _ (by omega)).trans h
    obtain ⟨r,s⟩ := ih rest guard
    have val : d.exit x 0=d.act (x 0) :=
      (out _ (by omega)).trans (b.trans (congrArg d.act (same _ (by omega)).symm))
    rw [ticks,cells,←after_after,compute,←val]
    exact ⟨r,s⟩

end Rule30.Two.Feedback.Five.Guarded
