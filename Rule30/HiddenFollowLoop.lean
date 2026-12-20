import Rule30.HiddenFollowRecord
import Rule30.HiddenTileCascade

/-!
The target ray can be more than one ray west of the address. This
allows an immediate read of the write in a path moving west in
physical coordinates. The law below quantifies over every assignment
of four independent cells and all continuations outside the cone.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

structure Gate where
  delay : Nat
  address : Nat
  left : Nat
  right : Nat
  s : Bool
  t : Bool

namespace Gate
variable {g : Gate} {p : Nat} {x y : Row} {j : Int}

def load (g : Gate) (p : Nat) (o a b c : Bool) :=
  Cascade.change (Cascade.change (Cascade.change (Cascade.change p 0 o) g.address a)
    g.left b) g.right c

def leftBit (g : Gate) (x : Row) (j : Int) := x (j+↑g.left) ^^ g.s
def rightBit (g : Gate) (x : Row) (j : Int) := x (j+↑g.right) ^^ g.t

def result (g : Gate) (x : Row) (j : Int) :=
  x j ^^ select (x (j+↑g.address)) (g.leftBit x j) (g.rightBit x j)

abbrev Valid (g : Gate) (p : Nat) :=
  0<g.address ∧ g.address≤2*g.delay ∧
  0<g.left ∧ g.left≤2*g.delay ∧ 0<g.right ∧ g.right≤2*g.delay ∧
  g.address≠g.left ∧ g.address≠g.right ∧ g.left≠g.right ∧
  (p.testBit g.left ^^ g.s)≠(p.testBit g.right ^^ g.t) ∧
  ∀ o a b c : Bool,
    (play (g.load p o a b c) g.delay).testBit 0=(o ^^ select a (b ^^ g.s) (c ^^ g.t))

def Guards (g : Gate) (x y : Row) (j : Int) :=
  ∀ i : Nat, 0<i → i≤2*g.delay → i≠g.address → i≠g.left → i≠g.right →
    y (j+↑i)=x (j+↑i)

structure Live (g : Gate) (x : Row) (j : Int) : Prop where
  different : g.leftBit x j≠g.rightBit x j
  universal : ∀ y, g.Guards x y j → frame y g.delay j=g.result y j

theorem Live.write (h : g.Live x j) : frame x g.delay j=g.result x j :=
  h.universal x (fun _ _ _ _ _ _ => rfl)

theorem sound (h : g.Valid p) (w : Strip x j (2*g.delay+1) p) : g.Live x j := by
  obtain ⟨_,_,_,l,_,r,_,_,_,d,e⟩ := h
  constructor
  · rw [leftBit,rightBit,w g.left (by omega),w g.right (by omega)]
    exact d
  intro y a
  let q := g.load p (y j) (y (j+↑g.address)) (y (j+↑g.left)) (y (j+↑g.right))
  have z : Strip y j (2*g.delay+1) q := by
    intro i hi
    dsimp only [q,load]
    rw [Cascade.change_bit,Cascade.change_bit,Cascade.change_bit,Cascade.change_bit]
    by_cases u : i=g.right
    · rw [if_pos u,u]
    rw [if_neg u]
    by_cases v : i=g.left
    · rw [if_pos v,v]
    rw [if_neg v]
    by_cases f : i=g.address
    · rw [if_pos f,f]
    rw [if_neg f]
    by_cases b : i=0
    · rw [if_pos b,b,Int.natCast_zero,Int.add_zero]
    rw [if_neg b,a i (by omega) (by omega) f v u,w i hi]
  have out := evolve z g.delay 0 (by omega)
  rw [Int.natCast_zero,Int.add_zero] at out
  exact out.trans (e _ _ _ _)

end Gate

end Rule30.HiddenFollow.Loop
