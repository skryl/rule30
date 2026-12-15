import Rule30.DoubleLiveRouteGridLocal

/-!
Repeated local returns for an arbitrary finite table. The packet
invariant depends only on the unconsumed suffix. This makes the
next command insensitive to arbitrary data east of the launch.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)
open Double.Live

variable {m h t i j x y : Nat} {p : Table m} {s : State m} {z : Row}

theorem drop_add (b : Train) (i j : Nat) : drop (drop b i) j=drop b (i+j) := by
  funext u
  simp only [drop,Nat.add_assoc]

theorem Aligned.after {q q' : Label m} {t' i' j' d : Nat}
    (g : Aligned p h x y t i j q z) (e : address h t i j q+d=address h t' i' j' q') :
    Aligned p h x y t' i' j' q' (run z (64*(span m*d))) := by
  have f := Fits.after g (span m*d)
  rw [drop_add,drop_add,← Nat.mul_add,e] at f
  exact f

def Position (p : Table m) (h x y t : Nat) (s : State m) (z : Row) :=
  ∃ i j, Cursor h t x y s i j ∧ Aligned p h x y t i j s.pc z

theorem Position.packet (a : Position p h x y t s z) (l : t≤h) :
    Packet s.pc (p s.pc) (decide (0<s.x)) (decide (0<s.y)) z := by
  obtain ⟨i,j,c,g⟩ := a
  obtain ⟨u,v⟩ := c.cap l
  have f := g.packet l u v
  have r := c.xValue
  have d := c.yValue
  rw [show decide (h<x+i)=decide (0<s.x) by rw [decide_eq_decide];omega,
    show decide (h<y+j)=decide (0<s.y) by rw [decide_eq_decide];omega] at f
  exact f

theorem Position.advance (a : Position p h x y t s z) (l : t<h) :
    radius m≤lag m h z ∧ Position p h x y (t+1) (step p s) (jump m h z) := by
  have f := a.packet (Nat.le_of_lt l)
  obtain ⟨i,j,c,g⟩ := a
  obtain ⟨u,v⟩ := c.offset l p
  rw [jump,lag,f.pc,f.choice]
  exact ⟨Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ u),_,_,(c.next l p).1,g.after v⟩

theorem Position.iterate (a : Position p h x y t s z) {k : Nat} (l : t+k≤h) :
    Position p h x y (t+k) (iterateSource (step p) s k) (iterateSource (jump m h) z k) := by
  induction k generalizing t s z with
  | zero => exact a
  | succ k ih =>
    rw [iterateSource,iterateSource,show t+k.succ=t+1+k by omega]
    exact ih (a.advance (by omega)).2 (by omega)

def boot (h : Nat) (q : Label m) (z : Row) := run z (date h 0 h h q)
def visit (h : Nat) (q : Label m) (z : Row) (t : Nat) :=
  iterateSource (jump m h) (boot h q z) t

theorem Ready.start (g : Ready p h s.x s.y z) :
    Position p h s.x s.y 0 s (boot h s.pc z) :=
  ⟨h,h,start_cursor h s,g.aligned _ _ _ _⟩

theorem Ready.run (g : Ready p h s.x s.y z) (l : t≤h) :
    Position p h s.x s.y t (iterateSource (step p) s t) (visit h s.pc z t) := by
  simpa only [Nat.zero_add] using g.start.iterate (k:=t) (by omega)

theorem visit_next (h : Nat) (q : Label m) (z : Row) (t : Nat) :
    visit h q z (t+1)=jump m h (visit h q z t) := by
  unfold visit
  generalize boot h q z=w
  induction t generalizing w with
  | zero => rfl
  | succ t ih => rw [iterateSource,ih];rfl

/-- This is a subsequence of a single orbit with a positive gap
large enough to finish every physical read. -/
theorem Ready.times (g : Ready p h s.x s.y z) (l : t≤h) :
    ∃ n, visit h s.pc z t=Rule30.run z n ∧
      (t<h → radius m≤lag m h (visit h s.pc z t) ∧
        visit h s.pc z (t+1)=Rule30.run z (n+lag m h (visit h s.pc z t))) := by
  have aux : ∃ n, visit h s.pc z t=Rule30.run z n := by
    induction t with
    | zero => exact ⟨_,rfl⟩
    | succ t ih =>
      obtain ⟨n,v⟩ := ih (by omega)
      refine ⟨n+lag m h (visit h s.pc z t),?_⟩
      rw [visit_next,jump,v,run_add]
  obtain ⟨n,v⟩ := aux
  refine ⟨n,v,fun f => ⟨((g.run l).advance f).1,?_⟩⟩
  rw [visit_next,jump,v,run_add]

end Rule30.Two.Grid
