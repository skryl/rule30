import Rule30.ForwardLoomGlass

/-! Patching a clock without changing its upper table or any
already installed local output. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Flare (inspect interior)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Ruler (frame)

structure Deck (r : Nat) where
  c : Clock
  power : c.P=2^r

def Ready (f : Rule) (c : Clock) (i : Nat) :=
  ∀s,read (c.row (launch (3*i) [s])) (slot c i)=(s,f i s)

structure Covers (a b : Clock) (p : Int) : Prop where
  d : a.d=b.d
  P : a.P=b.P
  E : a.E=b.E
  x : ∀i≥p,a.x i=b.x i

variable {a b c : Clock} {p q : Int} {f : Rule} {j : Nat}

theorem Covers.trans (h : Covers a b p) (k : Covers b c q) (l : p≤q) :
    Covers a c q :=
  ⟨h.d.trans k.d,h.P.trans k.P,h.E.trans k.E,
    fun i g => (h.x i (by omega)).trans (k.x i g)⟩

theorem Covers.table (h : Covers a b p) (l : p≤b.d) (m : Nat) :
    a.table m a.x=b.table m b.x := by
  unfold Clock.table
  rw [h.d,h.P]
  congr 1
  funext i
  exact Ruler.same h.x _ _ (by omega)

theorem Covers.row (h : Covers a b p) (n : Nat) (i : Int) (l : p≤i) :
    a.row n i=b.row n i := by
  rw [Clock.row,h.P,Ruler.same h.x _ _ l]
  rfl

theorem Covers.tap (h : Covers a b p) (l : p≤b.tap j) :
    a.tap j=b.tap j := by
  apply Rightmost.unique (a.change j)
  constructor
  · rw [h.row _ _ l,h.x _ l]
    exact (b.change j).1
  intro i g
  rw [h.row _ _ (by omega),h.x _ (by omega)]
  exact (b.change j).2 _ g

theorem Covers.point (h : Covers a b p) (l : p≤slot b j) :
    slot a j=slot b j := h.tap l

theorem Covers.ready (h : Covers a b p) (l : p≤slot b j-2) (k : Ready f b j) :
    Ready f a j := by
  intro s
  rw [h.point (j:=j) (by omega),←k s,read,read,h.row _ (slot b j) (by omega)]
  congr 1
  apply h.row
  split <;> omega

theorem spaced (c : Clock) (i : Nat) : slot c (i+1)≤slot c i-3 := by
  unfold slot
  rw [show 3*(i+1)+1=3*i+1+1+1+1 by omega]
  have := c.decrease (3*i+1)
  have := c.decrease (3*i+1+1)
  have := c.decrease (3*i+1+1+1)
  omega

theorem below (c : Clock) {i j : Nat} (h : i<j) : slot c j≤slot c i-3 := by
  have g := spaced c i
  obtain h|h := Nat.eq_or_lt_of_le (show i+1≤j by omega)
  · exact h ▸ g
  have l : slot c j<slot c (i+1) := c.decreasing (by omega)
  omega

theorem bound (c : Clock) (i : Nat) : slot c i+1≤c.d-↑i := by
  induction i with
  | zero => have := c.decrease 0;change c.tap (0+1)+1≤_;unfold Clock.tap at *;omega
  | succ i ih => have := spaced c i;omega

namespace Deck
variable {r : Nat} (a : Deck r) (f : Rule) (i : Nat)

def push : Deck r where
  c := {
    x := prepared f a.c i
    d := a.c.d
    P := a.c.P
    E := a.c.E
    H := by
      intro j l
      have := bound a.c i
      rw [Ruler.same (keep f a.c i) _ _ (by omega),keep f a.c i _ (by omega)]
      exact a.c.H _ l
    B := fun k => (a.c.d-inspect (slot a.c i-2) (2^(r+k))).toNat
    L := by
      intro k
      have := bound a.c i
      have := interior (slot a.c i-2) (2^(r+k))
      rw [a.power,←Nat.pow_add,
        show a.c.d-↑(a.c.d-inspect (slot a.c i-2) (2^(r+k))).toNat=
          inspect (slot a.c i-2) (2^(r+k)) by omega]
      exact (base f a.c i).changed _
  }
  power := a.power

theorem cover : Covers (a.push f i).c a.c (slot a.c i+1) :=
  ⟨rfl,rfl,rfl,keep f a.c i⟩

theorem stays : slot (a.push f i).c i=slot a.c i := by
  apply Rightmost.unique ((a.push f i).c.change (3*i+1))
  have d := a.c.change (3*i+1)
  constructor
  · have z : frame a.c.x (a.c.P*2^(3*i+1)) (slot a.c i)≠frame a.c.x 0 (slot a.c i) := by
      rw [Ruler.origin]
      exact d.1
    have g := moved (keep f a.c i) z
    rw [Ruler.origin] at g
    exact g
  intro j l
  rw [(a.cover f i).row _ _ (by omega),(a.cover f i).x _ (by omega)]
  exact d.2 j l

theorem ready : Ready f (a.push f i).c i := by
  intro s
  rw [a.stays f i]
  exact result f a.c i s

end Deck
end Rule30.ForwardLoom.Glass
