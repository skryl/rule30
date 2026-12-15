import Rule30.DoubleLiveRouteTripleTape

/-!
A return reads one trace of ternary AND outputs, finds the first
clock marker for the chosen direction and counts the second part
of the reflected interval. It knows only the number of labels.
-/
namespace Rule30.Two.Grid.Triple
open Ray (Label Table State)
open Double.Live
open Mirror (place rank rev direction distance pitch mark twice)

variable {m h t i j k d x y : Nat} {p : Program m} {q : Label m} {s : State m}
  {a : Train}

def hit (m : Nat) (a : Train) (k : Nat) := beacon (direction (route m a)) (block m a k)
def First (m : Nat) (a : Train) (k : Nat) :=
  hit m a k=true ∧ ∀ j<k, hit m a j=false
def Last (m : Nat) (a : Train) := ∃ k, First m a k ∧ block m a k 2=true
def wait (m : Nat) (a : Train) (k : Nat) :=
  twice k (label m a) (destination (label m a) (route m a)) (block m a k 1)
def Jump (m : Nat) (a : Train) (d : Nat) :=
  ∃ k, First m a k ∧ block m a k 2=false ∧ d=wait m a k ∧ 0<k ∧ k<d

theorem First.unique (u : First m a k) (v : First m a j) : k=j := by
  by_cases l : k<j
  · exact False.elim (Bool.noConfusion (u.1.symm.trans (v.2 k l)))
  by_cases r : j<k
  · exact False.elim (Bool.noConfusion (v.1.symm.trans (u.2 j r)))
  omega

theorem Jump.unique (u : Jump m a d) (v : Jump m a j) : d=j := by
  obtain ⟨k,f,_,rfl,_⟩ := u
  obtain ⟨l,g,_,rfl,_⟩ := v
  rw [f.unique g]

theorem Last.closed (u : Last m a) (v : Jump m a d) : False := by
  obtain ⟨i,f,e⟩ := u
  obtain ⟨j,g,r,_⟩ := v
  rw [f.unique g,r] at e
  contradiction

def Position (p : Program m) (h x y t : Nat) (s : State m) (a : Train) :=
  ∃ i j, Cursor h t x y s i j ∧ aligned p h x y (place h t i j s.pc) a

theorem Position.packet (g : Position p h x y t s a) (l : t≤h) :
    Packet p s.pc (decide (0<s.x)) (decide (0<s.y)) a := by
  obtain ⟨i,j,c,b⟩ := g
  obtain ⟨u,v⟩ := c.cap l
  have f := Triple.packet b l u v
  have r := c.xValue
  have d := c.yValue
  rw [show decide (h<x+i)=decide (0<s.x) by rw [decide_eq_decide];omega,
    show decide (h<y+j)=decide (0<s.y) by rw [decide_eq_decide];omega] at f
  exact f

theorem reach_mark (g : aligned p h x y (place h t i j q) a) (l : t≤h)
    (e : i<width h) (b : j<width h) (r : direction (route m a)=d) (f : d<6) :
    let k := distance h t i j q d
    First m a k ∧ block m a k 1=rev t ∧ block m a k 2=decide (t=h) := by
  obtain ⟨_,u⟩ := Mirror.current t e b q d
  let y₀ := Mirror.offset (layer m h) (rev t) (rank h i j q)
  let k := distance h t i j q d
  have w : y₀+k=mark m h (rev t) d := by
    unfold place at u
    unfold y₀ k
    omega
  have middle : atSlot p h x y t (mark m h (rev t) d) (block m a k) := by
    rw [atSlot,← u];exact g.after _
  obtain ⟨g₁,g₂⟩ := Mirror.mark_gap m h (rev t) d
  have near (j' : Nat) : atSlot p h x y t (y₀+j') (block m a j') := by
    rw [atSlot,← Nat.add_assoc];exact g.after _
  refine ⟨⟨?_,?_⟩,middle.tags l g₂ g₁⟩
  · rw [hit,r,middle.probe l g₂ f,decide_eq_true rfl]
  intro j' l'
  change j'<k at l'
  rw [hit,r,(near j').probe l (by omega) f,decide_eq_false (by omega)]

theorem Position.last (u : Position p h x y h s a) : Last m a := by
  have b := u.packet (Nat.le_refl _)
  obtain ⟨_,_,c,g⟩ := u
  obtain ⟨f,_,v⟩ := reach_mark g (Nat.le_refl _) (c.cap (Nat.le_refl _)).1
    (c.cap (Nat.le_refl _)).2 (congrArg direction b.route) (Mirror.dir_lt (freeze p s) s)
  exact ⟨_,f,by simpa using v⟩

theorem Position.advance (u : Position p h x y t s a) (l : t<h) :
    ∃ d, Jump m a d ∧ Position p h x y (t+1) (next p s) (block m a d) := by
  have b := u.packet (Nat.le_of_lt l)
  obtain ⟨i,j,c,g⟩ := u
  obtain ⟨e,v⟩ := c.cap (Nat.le_of_lt l)
  obtain ⟨f,r,n⟩ := reach_mark g (Nat.le_of_lt l) e v
    (congrArg direction b.route) (Mirror.dir_lt (freeze p s) s)
  obtain ⟨d,w,e⟩ := Mirror.timing c l (freeze p s)
  let k := distance h t i j s.pc (direction (exit (freeze p s) s))
  have a' : wait m a k=twice k s.pc.val (destination s.pc.val (exit (freeze p s) s)) (rev t) := by
    change block m a k 1=rev t at r
    rw [wait,b.label,r,b.route];rfl
  refine ⟨wait m a k,⟨k,f,n.trans (decide_eq_false (by omega)),rfl,d,by rw [a'];exact w⟩,
    _,_,(c.next l (freeze p s)).1,?_⟩
  rw [a',next,← e]
  exact g.after _

end Rule30.Two.Grid.Triple
