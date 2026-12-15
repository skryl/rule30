import Rule30.CompassBellCrestSelectorCascadeSwap

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

abbrev Tape := List (Bool × Bool)

def ray (k : Nat) := (-19:Int)-2*↑k
def date (w : List Bool) (k : Nat) := arrival w+44+k
def site (w : List Bool) (k : Nat) := (↑(arrival w):Int)+25-↑k

def read (p : Tape) (i : Int) :=
  let n := (-20-i).toNat
  let ab := p[n/2]?.getD (false,true)
  if n%2=0 then !ab.2 ^^ ab.1 else !ab.2

def attach (x : Row) (p : Tape) : Row :=
  fun i => if i< -19 then read p i else x i

theorem step (k : Nat) : ray (k+1)=ray k-2 := by unfold ray;omega

theorem upper (x : Row) (p : Tape) : Above (attach x p) x (-19) := by
  intro i hi;rw [attach,if_neg (by omega)]

theorem lower (x : Row) (p : Tape) (i : Int) (h : i<ray p.length) :
    attach x p i=false := by
  unfold ray at h
  rw [attach,if_pos (by omega),read]
  rw [List.getElem?_eq_none (by omega)]
  split <;> rfl

theorem common (x : Row) (u v z : Tape) :
    Above (attach x (u++v)) (attach x (u++z)) (ray u.length) := by
  intro i hi
  rw [attach,attach]
  split
  · unfold ray at hi
    unfold read
    dsimp only
    rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  rfl

theorem command (x : Row) (u v : Tape) (a b : Bool) :
    let y := attach x (u++(a,b)::v)
    y (ray u.length-2)=(!b) ∧ y (ray u.length-1)=(!b ^^ a) := by
  dsimp only
  unfold ray
  rw [attach,attach,if_pos (by omega),if_pos (by omega)]
  unfold read
  dsimp only
  rw [show (-20-((-19:Int)-2*↑u.length-2)).toNat/2=u.length by omega,
    show (-20-((-19:Int)-2*↑u.length-1)).toNat/2=u.length by omega,
    if_neg (by omega),if_pos (by omega),List.getElem?_append_right (by omega),
    Nat.sub_self]
  exact ⟨rfl,rfl⟩

theorem command_delta (x : Row) (u v z : Tape) (a b c d : Bool) :
    Delta (attach x (u++(a,b)::v)) (attach x (u++(c,d)::z))
      (ray u.length) (a ^^ c) (b ^^ d) := by
  refine ⟨common x u _ _,?_,?_⟩
  · rw [(command x u v a b).1,(command x u z c d).1]
    cases b <;> cases d <;> rfl
  rw [(command x u v a b).2,(command x u z c d).2]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Rule30.HiddenTile.Selector.Cascade
