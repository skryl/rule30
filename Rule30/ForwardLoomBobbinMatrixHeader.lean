import Rule30.ForwardLoomBobbinMatrixClock

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

def baseAt (n : Nat) := post (n/5+3)
def beginAt (n : Nat) := baseAt n+1+↑(n%5)

/-- The first high on the group boundaries, then the next high, locate
the header and determine the number of binary input sites to read. -/
def Header (x : Row) (n : Nat) :=
  x (baseAt n)=true ∧ (∀i,i<n/5+3 → x (post i)=false) ∧
  x (beginAt n)=true ∧ ∀i : Int,baseAt n<i → i<beginAt n → x i=false

def tape (x : Row) (n : Nat) : Word := List.ofFn fun i : Fin n => x (pos i.val)

theorem boundary (q : Nat) : Stripe.base (post q)=false := by
  rw [Stripe.base,Poll.sea,post,show ((0-(533:Int)*↑q)%533).toNat=0 by omega]
  decide

theorem postLow (w : Word) (q : Nat) : layer w (post q)=false := by
  rw [layer,patch,boundary,missing]
  · rfl
  unfold entry post
  omega

theorem header (w : Word) : Header (board w) w.length := by
  have l : roof w<root w := by unfold root;omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [show baseAt w.length=roof w from rfl,board,if_neg (by omega),if_pos l]
    simp
  · intro i u
    rw [board,if_pos (by unfold roof post;omega),postLow]
  · rw [show beginAt w.length=root w from rfl,board,if_neg (by omega),if_neg (by omega),
      Int.sub_self]
    rfl
  intro i u v
  change roof w<i at u
  change i<root w at v
  rw [board,if_neg (by omega),if_pos v,decide_eq_false (by omega)]

theorem Header.unique {n m : Nat} {x : Row} (a : Header x n) (b : Header x m) : n=m := by
  have f {u v : Nat} (p : Header x u) (q : Header x v) : ¬u/5<v/5 := by
    intro l
    exact Bool.false_ne_true ((q.2.1 _ (by omega : u/5+3<v/5+3)).symm.trans p.1)
  have g : n/5=m/5 := Nat.le_antisymm (Nat.le_of_not_lt (f b a)) (Nat.le_of_not_lt (f a b))
  have k {u v : Nat} (p : Header x u) (q : Header x v) (z : u/5=v/5) : ¬u%5<v%5 := by
    intro l
    have e : baseAt u=baseAt v := by rw [baseAt,baseAt,z]
    have r := q.2.2.2 (beginAt u) (by unfold beginAt;omega) (by unfold beginAt;omega)
    exact Bool.false_ne_true (r.symm.trans p.2.2.1)
  have := k a b g
  have := k b a g.symm
  omega

theorem identified (w : Word) (n : Nat) : Header (board w) n ↔ n=w.length :=
  ⟨fun a => a.unique (header w),fun e => e.symm ▸ header w⟩

theorem read (w : Word) : tape (board w) w.length=w := by
  unfold tape
  apply List.ext_getElem (by rw [List.length_ofFn])
  intro i _ l
  rw [List.getElem_ofFn,plain l]

end Rule30.ForwardLoom.Bobbin.Matrix
