import Rule30.DoubleLiveRouteTripleGate
import Rule30.DoubleLiveRouteTripleEncoding
import Rule30.DoubleLiveRouteMirrorFirst

/-!
The same reflected clock works for the four-way program. Every
read, including a marker or the final flag, uses the single cell
at site 1, phase 55. Different packet lengths only affect the
conversion from packet indices to physical tick counts.
-/
namespace Rule30.Two.Grid.Triple
open Ray (Label Table State)
open Double.Live
open Mirror (pitch owner mark rev place rank offset_lt rank_lt mark_gap)

variable {m h t i j k d x y : Nat} {p : Program m} {q : Label m}
  {z : Row} {a : Train}

def column (z : Row) : Train := fun n => run z (64*n+55) 1
def block (m : Nat) (a : Train) (k : Nat) := drop a (length m*k)
def launch (m : Nat) (z : Row) (k : Nat) := run z (64*(length m*k))

theorem launch_eq (m : Nat) (z : Row) (k : Nat) :
    block m (column z) k=column (launch m z k) := by
  funext i
  simp only [block,drop,column,launch,Nat.mul_add,Nat.add_assoc,run_add]

def fixed (b : Bool) : Lane := ⟨b,true,true⟩

def clock (m h t j r : Nat) :=
  if r=0 then false else if r=1 then rev t else if r=2 then decide (t=h)
  else decide (j=mark m h (rev t) (r-3))

def unitAt (p : Program m) (h x y t j r : Nat) : Lane :=
  let q := Residue.read m (owner m h t j)
  let v := owner m h t j/(m+1)
  if j<2*layer m h then
    if r<4 then fixed (decide (r=0))
    else candidate p q (decide (h<x+v/width h)) (decide (h<y+v%width h)) (r/4-1) (r%4)
  else fixed (clock m h t j r)

/-- No program pin reads an operand. No left pin reads the table
or right operand, and no right pin reads the table or left operand. -/
theorem independent (p w : Program m) (h x y b c t j r : Nat) :
    (unitAt p h x y t j r).permit=(unitAt p h b c t j r).permit ∧
    (unitAt p h x y t j r).left=(unitAt w h x c t j r).left ∧
    (unitAt p h x y t j r).right=(unitAt w h b y t j r).right := by
  simp only [unitAt]
  split
  · split
    · exact ⟨rfl,rfl,rfl⟩
    exact separate _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl,rfl,rfl⟩

def extent (m h : Nat) := length m*(pitch m h*(h+1))

def tape (p : Program m) (h x y : Nat) : Tape := fun n =>
  let v := n/length m
  if n<extent m h then unitAt p h x y (v/pitch m h) (v%pitch m h) (n%length m)
  else idle

def aligned (p : Program m) (h x y k : Nat) (a : Train) :=
  ∀ n, a n=(tape p h x y (length m*k+n)).out

def atSlot (p : Program m) (h x y t j : Nat) (a : Train) :=
  aligned p h x y (pitch m h*t+j) a

theorem aligned.after (g : aligned p h x y k a) (d : Nat) :
    aligned p h x y (k+d) (block m a d) := by
  intro n
  rw [block,drop,g,Nat.mul_add,Nat.add_assoc]

private theorem lower {a b c w : Nat} (l : a<b) (e : c<w) : w*a+c<w*b := by
  have g := Nat.mul_le_mul_left w (show a+1≤b from l)
  rw [Nat.mul_succ] at g
  omega

theorem atSlot.read (g : atSlot p h x y t j a) (l : t≤h)
    (u : j<pitch m h) {r : Nat} (e : r<length m) :
    a r=(unitAt p h x y t j r).out := by
  have f := lower (lower (Nat.lt_succ_of_le l) u) e
  have v : 0<length m := by unfold length;omega
  have w : 0<pitch m h := by have := (Mirror.large m h).1;unfold pitch;omega
  unfold atSlot aligned at g
  rw [g]
  simp only [tape,extent,if_pos f,Nat.mul_add_mod,Nat.mul_add_div v,
    Nat.div_eq_of_lt e,Nat.add_zero,Nat.mod_eq_of_lt e,Nat.mul_add_div w,Nat.div_eq_of_lt u,
    Nat.mod_eq_of_lt u]

theorem packet (g : aligned p h x y (place h t i j q) a) (l : t≤h)
    (e : i<width h) (b : j<width h) :
    Packet p q (decide (h<x+i)) (decide (h<y+j)) a := by
  intro r u d f
  have w := offset_lt (rank_lt e b q) (rev t)
  have v : Mirror.offset (layer m h) (rev t) (rank h i j q)<pitch m h := by unfold pitch;omega
  rw [atSlot.read g l v (by unfold slot length;omega)]
  simp only [unitAt,Mirror.unmirror e b,if_pos w,
    if_neg (show ¬slot r d<4 by unfold slot;omega)]
  simp only [Residue.read,rank,address,Nat.mul_zero,Nat.zero_add,Nat.mul_add_mod,
    Nat.mod_eq_of_lt q.isLt,Fin.eta,Nat.mul_add_div (show 0<m+1 by omega),
    Nat.div_eq_of_lt q.isLt,Nat.add_zero,Nat.mul_add_div (show 0<width h by unfold width;omega),
    Nat.div_eq_of_lt b,Nat.mod_eq_of_lt b,show slot r d/4-1=r by unfold slot;omega,
    show slot r d%4=d by unfold slot;omega]

def beacon (d : Nat) (a : Train) := !a 0 && a (d+3)

theorem atSlot.probe (g : atSlot p h x y t j a) (l : t≤h)
    (u : j<pitch m h) (f : d<6) : beacon d a=decide (j=mark m h (rev t) d) := by
  have r : d+3<length m := by unfold length span;omega
  rw [beacon,g.read l u (by omega),g.read l u r]
  by_cases e : j<2*layer m h
  · have v := mark_gap m h (rev t) d
    rw [decide_eq_false (show j≠mark m h (rev t) d by omega)]
    simp [unitAt,e,Lane.out,fixed]
  simp [unitAt,e,Lane.out,fixed,clock,show d+3≠2 by omega,show d+3≠1 by omega]

theorem atSlot.tags (g : atSlot p h x y t j a) (l : t≤h)
    (u : j<pitch m h) (e : 2*layer m h≤j) : a 1=rev t ∧ a 2=decide (t=h) := by
  rw [g.read l u (by unfold length;omega : 1<length m),
    g.read l u (by unfold length;omega : 2<length m)]
  simp [unitAt,Nat.not_lt.mpr e,fixed,Lane.out,clock]

end Rule30.Two.Grid.Triple
