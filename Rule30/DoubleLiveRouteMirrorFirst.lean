import Rule30.DoubleLiveRouteMirrorTape

/-!
A single observer for every finite horizon. Read the current local
edge. At packet intervals sample its marker until the first hit.
The marker also carries a last-layer flag. The return interval is
twice the waiting time with a finite correction for the labels.
-/
namespace Rule30.Two.Grid.Mirror
open Ray (Label Table State)

def sample (m : Nat) (z : Row) (k : Nat) := run z (radius m*k)
def hit (m : Nat) (z : Row) (k : Nat) :=
  beacon (direction (choice m z)) (sample m z k)

def First (m : Nat) (z : Row) (k : Nat) :=
  hit m z k=true ∧ ∀ j<k, hit m z j=false

def Last (m : Nat) (z : Row) :=
  ∃ k, First m z k ∧ final (sample m z k)=true

def wait (m : Nat) (z : Row) (k : Nat) :=
  twice k (pc m z) (destination (pc m z) (choice m z)) (orientation (sample m z k))

def Next (m : Nat) (z w : Row) :=
  ∃ k, First m z k ∧ final (sample m z k)=false ∧ w=sample m z (wait m z k)

/-- Finite prefixes of the increasing search. The fuel is merely
a limit on the prefix inspected, with no dependence on geometry. -/
def seek (m : Nat) (z : Row) : Nat → Option Nat
  | 0 => none
  | n+1 => match seek m z n with
    | some i => some i
    | none => if hit m z n then some n else none

variable {m h t i j x y k d : Nat} {q : Label m} {p : Table m} {s : State m}
  {z w v : Row}

theorem First.unique (a : First m z k) (b : First m z j) : k=j := by
  by_cases l : k<j
  · exact False.elim (Bool.noConfusion (a.1.symm.trans (b.2 k l)))
  by_cases r : j<k
  · exact False.elim (Bool.noConfusion (b.1.symm.trans (a.2 j r)))
  omega

theorem First.seek (a : First m z k) : Mirror.seek m z (k+1)=some k := by
  have f : ∀ j≤k, Mirror.seek m z j=none := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      rw [Mirror.seek,ih (by omega),a.2 j h];rfl
  rw [Mirror.seek,f _ (Nat.le_refl _),a.1];rfl

theorem Next.unique (a : Next m z w) (b : Next m z v) : w=v := by
  obtain ⟨i,f,_,rfl⟩ := a
  obtain ⟨j,g,_,rfl⟩ := b
  rw [f.unique g]

theorem Last.closed (a : Last m z) (b : Next m z v) : False := by
  obtain ⟨i,f,e⟩ := a
  obtain ⟨j,g,r,_⟩ := b
  rw [f.unique g,r] at e
  contradiction

theorem dir_lt (p : Table m) (s : State m) : direction (exit p s)<6 := by
  unfold exit
  cases p s.pc <;> cases decide (0<s.x) <;> cases decide (0<s.y) <;> simp [direction,edge]

def Position (p : Table m) (h x y t : Nat) (s : State m) (z : Row) :=
  ∃ i j, Cursor h t x y s i j ∧ aligned p h x y (place h t i j s.pc) z

theorem Position.packet (a : Position p h x y t s z) (l : t≤h) :
    Packet s.pc (p s.pc) (decide (0<s.x)) (decide (0<s.y)) z := by
  obtain ⟨i,j,c,g⟩ := a
  obtain ⟨u,v⟩ := c.cap l
  have f := Mirror.packet g l u v
  have r := c.xValue
  have d := c.yValue
  rw [show decide (h<x+i)=decide (0<s.x) by rw [decide_eq_decide];omega,
    show decide (h<y+j)=decide (0<s.y) by rw [decide_eq_decide];omega] at f
  exact f

theorem reach_mark (g : aligned p h x y (place h t i j q) z) (l : t≤h)
    (a : i<width h) (b : j<width h) (e : direction (choice m z)=d) (f : d<6) :
    let k := distance h t i j q d
    First m z k ∧ orientation (sample m z k)=rev t ∧
      final (sample m z k)=decide (t=h) := by
  obtain ⟨v,u⟩ := current t a b q d
  let y₀ := offset (layer m h) (rev t) (rank h i j q)
  let k := distance h t i j q d
  have p' : y₀+k=mark m h (rev t) d := by
    unfold place at u
    unfold y₀ k
    omega
  have middle : atSlot p h x y t (mark m h (rev t) d) (sample m z k) := by
    rw [atSlot,← u];exact g.after
  obtain ⟨g₁,g₂⟩ := mark_gap m h (rev t) d
  have near (j' : Nat) : atSlot p h x y t (y₀+j') (sample m z j') := by
    rw [atSlot,← Nat.add_assoc]
    exact g.after
  refine ⟨⟨?_,?_⟩,middle.tags l g₂ g₁⟩
  · rw [hit,e,middle.probe l g₂ f,decide_eq_true rfl]
  intro j' l'
  change j'<k at l'
  rw [hit,e,(near j').probe l (by omega) f,decide_eq_false (by omega)]

theorem Position.observed (a : Position p h x y t s z) (l : t≤h) :
    ∃ k, First m z k ∧ seek m z (k+1)=some k ∧
      orientation (sample m z k)=rev t ∧ final (sample m z k)=decide (t=h) := by
  have b := a.packet l
  obtain ⟨i,j,c,g⟩ := a
  obtain ⟨f,u,v⟩ := reach_mark g l (c.cap l).1 (c.cap l).2
    (congrArg direction b.choice) (dir_lt p s)
  exact ⟨_,f,f.seek,u,v⟩

theorem Position.last (a : Position p h x y h s z) : Last m z := by
  obtain ⟨k,f,_,_,v⟩ := a.observed (Nat.le_refl h)
  exact ⟨k,f,by simpa using v⟩

theorem Position.advance (a : Position p h x y t s z) (l : t<h) :
    ∃ w k, First m z k ∧ 0<k ∧ k<wait m z k ∧ Next m z w ∧
      Position p h x y (t+1) (step p s) w := by
  have b := a.packet (Nat.le_of_lt l)
  obtain ⟨i,j,c,g⟩ := a
  obtain ⟨u,v⟩ := c.cap (Nat.le_of_lt l)
  obtain ⟨f,r,n⟩ := reach_mark g (Nat.le_of_lt l) u v
    (congrArg direction b.choice) (dir_lt p s)
  obtain ⟨d,w,e⟩ := timing c l p
  let k := distance h t i j s.pc (direction (exit p s))
  have a : wait m z k=twice k s.pc.val (destination s.pc.val (exit p s)) (rev t) := by
    change orientation (sample m z k)=rev t at r
    rw [wait,b.pc,r,b.choice];rfl
  refine ⟨sample m z (wait m z k),k,f,d,by rw [a];exact w,
    ⟨k,f,by exact n.trans (decide_eq_false (by omega)),rfl⟩,
    _,_,(c.next l p).1,?_⟩
  rw [a,← e]
  exact g.after

end Rule30.Two.Grid.Mirror
