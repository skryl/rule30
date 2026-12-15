import Rule30.DoubleLiveRouteMirrorClock
import Rule30.DoubleLiveRouteWrite

/-!
The grid alternates forward and reversed layers. A gap between
layers carries six clock markers. Both the order of the data and
every marker position are independent of live branches.
-/
namespace Rule30.Two.Grid.Mirror
open Ray (Label Table State)
open Double.Live

variable {m h t i j d x y : Nat} {q : Label m} {p : Table m} {z : Row}

def owner (m h t j : Nat) :=
  if rev t then layer m h-1-j/2 else j/2

def control (p : Table m) (h t j r : Nat) :=
  let q := Residue.read m (owner m h t j)
  if j<2*layer m h then program q (p q) r
  else if r=0 then false else decide (j=mark m h (rev t) (r-1))

def data (m h x y t j r : Nat) :=
  let a := owner m h t j/(m+1)
  if j<2*layer m h then
    operands m (decide (h<x+a/width h)) (decide (h<y+a%width h)) r
  else if r=0 then rev t else if r=1 then decide (t=h) else false

def extent (m h : Nat) := span m*(pitch m h*(h+1))

def stream (m h : Nat) (f : Nat → Nat → Nat → Bool) : Train := fun n =>
  let a := n/span m
  if n<extent m h then f (a/pitch m h) (a%pitch m h) (n%span m) else false

def aligned (p : Table m) (h x y a : Nat) (z : Row) :=
  Fits z (drop (stream m h (control p h)) (span m*a))
    (drop (stream m h (data m h x y)) (span m*a))

def atSlot (p : Table m) (h x y t j : Nat) (z : Row) :=
  aligned p h x y (pitch m h*t+j) z

private theorem lower {a b c w : Nat} (l : a<b) (e : c<w) : w*a+c<w*b := by
  have g := Nat.mul_le_mul_left w (show a+1≤b from l)
  rw [Nat.mul_succ] at g
  omega

theorem stream_at (f : Nat → Nat → Nat → Bool) (g : t≤h) (l : j<pitch m h)
    {r : Nat} (u : r<span m) :
    drop (stream m h f) (span m*(pitch m h*t+j)) r=f t j r := by
  have a := lower (lower (Nat.lt_succ_of_le g) l) u
  have v : 0<span m := by unfold span;omega
  have w : 0<pitch m h := by have := (large m h).1;unfold pitch;omega
  simp only [drop,stream,extent,if_pos a,Nat.mul_add_mod,Nat.mul_add_div v,
    Nat.div_eq_of_lt u,Nat.add_zero,Nat.mod_eq_of_lt u,Nat.mul_add_div w,Nat.div_eq_of_lt l,
    Nat.mod_eq_of_lt l]

theorem unmirror (a : i<width h) (b : j<width h) (t : Nat) (q : Label m) :
    owner m h t (offset (layer m h) (rev t) (rank h i j q))=rank h i j q := by
  have f := rank_lt a b q
  unfold owner offset
  split <;> omega

theorem packet (g : aligned p h x y (place h t i j q) z) (l : t≤h)
    (a : i<width h) (b : j<width h) :
    Packet q (p q) (decide (h<x+i)) (decide (h<y+j)) z := by
  refine ⟨_,_,g,?_⟩
  intro r e
  have w := offset_lt (rank_lt a b q) (rev t)
  have u : offset (layer m h) (rev t) (rank h i j q)<pitch m h := by unfold pitch;omega
  rw [place,stream_at _ l u e,stream_at _ l u e]
  simp only [control,data,unmirror a b,if_pos w]
  simp only [Residue.read,rank,address,Nat.mul_zero,
    Nat.zero_add,Nat.mul_add_mod,Nat.mod_eq_of_lt q.isLt,Fin.eta,
    Nat.mul_add_div (show 0<m+1 by omega),Nat.div_eq_of_lt q.isLt,Nat.add_zero,
    Nat.mul_add_div (show 0<width h by unfold width;omega),Nat.div_eq_of_lt b,
    Nat.mod_eq_of_lt b,and_self]

theorem aligned.after {a b : Nat} (g : aligned p h x y a z) :
    aligned p h x y (a+b) (run z (radius m*b)) := by
  have f := Fits.after g (span m*b)
  rw [drop_add,drop_add,← Nat.mul_add] at f
  rw [radius,Nat.mul_assoc]
  exact f

/-- A marker has a low first program bit and a high bit for the
queried direction. The first two data bits report orientation and
end of the finite installation. -/
def beacon (d : Nat) (z : Row) := !z (-57) && run z (64*(d+1)+58) 1
def orientation (z : Row) := z (-59)
def final (z : Row) := !run z 123 0

theorem atSlot.probe (g : atSlot p h x y t j z) (l : t≤h)
    (u : j<pitch m h) (a : d<6) :
    beacon d z=decide (j=mark m h (rev t) d) := by
  have f := Route.raw g
  have r : d+1<span m := by have := bit_pos m;unfold span;omega
  rw [beacon,f.1,Route.first g,stream_at _ l u (by omega : 0<span m),stream_at _ l u r]
  by_cases e : j<2*layer m h
  · have v := mark_gap m h (rev t) d
    rw [decide_eq_false (show j≠mark m h (rev t) d by omega)]
    simp [control,e,program]
  simp [control,e]

theorem atSlot.tags (g : atSlot p h x y t j z) (l : t≤h)
    (u : j<pitch m h) (e : 2*layer m h≤j) :
    orientation z=rev t ∧ final z=decide (t=h) := by
  have f := Route.raw g
  rw [orientation,f.2.1,final,show 123=64*1+59 by rfl,Fits.emit g,level_c,Bool.not_not,
    stream_at _ l u (by unfold span;omega : 0<span m),
    stream_at _ l u (by unfold span;omega : 1<span m)]
  simp [data,Nat.not_lt.mpr e]

end Rule30.Two.Grid.Mirror
