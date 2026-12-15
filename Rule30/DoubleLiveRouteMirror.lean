import Rule30.DoubleLiveRouteMirrorFirst

/-!
All returns of the mirrored installation. The observer requires the
number of labels, and reads the initial label, instruction, terminal
marker and all later controls directly from the orbit. The horizon
is an installation parameter only.
-/
namespace Rule30.Two.Grid.Mirror
open Ray (Label Table State)
open Double.Live

variable {m h t x y : Nat} {p : Table m} {s : State m} {z w v : Row}

def board (p : Table m) (h : Nat) (q : Label m) (x y u : Nat) : Job where
  b := drop (stream m h (control p h)) (span m*place h 0 h h q)
  c := drop (stream m h (data m h x y)) (span m*place h 0 h h q)
  bound := extent m h
  word := u
  stopB k l := by simp [drop,stream,if_neg (show ¬span m*place h 0 h h q+k<extent m h by omega)]
  stopC k l := by simp [drop,stream,if_neg (show ¬span m*place h 0 h h q+k<extent m h by omega)]

def load (p : Table m) (h : Nat) (q : Label m) (v : List Bool) :=
  board p h q (v.count true) (v.count false) 0

def encoder (p : Table m) (h : Nat) (q : Label m) := encoding (load p h q)

def installed (p : Table m) (h : Nat) (s : State m) :=
  (encoder p h s.pc).row (input s.x s.y)

theorem prepare (p : Table m) (h : Nat) (s : State m) :
    Position p h s.x s.y 0 s (installed p h s) := by
  have g : load p h s.pc (input s.x s.y)=board p h s.pc s.x s.y 0 := by
    simp [load,input,List.count_replicate]
  rw [installed,encoder,encoded,g]
  exact ⟨h,h,start_cursor h s,fits_seed _ _ _⟩

inductive Visit (m : Nat) (z : Row) : Nat → Row → Prop where
  | start : Visit m z 0 z
  | more {t : Nat} {w v : Row} : Visit m z t w → Next m w v → Visit m z (t+1) v

theorem Visit.unique (a : Visit m z t w) (b : Visit m z t v) : w=v := by
  induction a generalizing v with
  | start => cases b;rfl
  | more c d ih =>
    cases b with
    | more e f => have r := ih e;subst_vars;exact d.unique f

theorem Visit.orbit (a : Visit m z t w) : ∃ n, w=run z n := by
  induction a with
  | start => exact ⟨0,rfl⟩
  | more c d ih =>
    obtain ⟨n,rfl⟩ := ih
    obtain ⟨k,_,_,rfl⟩ := d
    exact ⟨_,(run_add _ _ _).symm⟩

private theorem more (p : Table m) (s : State m) (t : Nat) :
    iterateSource (step p) s (t+1)=step p (iterateSource (step p) s t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [iterateSource,ih];rfl

theorem Visit.reached (a : Visit m (installed p h s) t w) :
    t≤h ∧ Position p h s.x s.y t (iterateSource (step p) s t) w := by
  induction a with
  | start => exact ⟨Nat.zero_le _,prepare _ _ _⟩
  | @more t w v c d ih =>
    obtain ⟨l,g⟩ := ih
    by_cases f : t=h
    · subst t;exact False.elim (g.last.closed d)
    obtain ⟨u,_,_,_,_,e,b⟩ := g.advance (by omega)
    rw [d.unique e,Mirror.more]
    exact ⟨by omega,b⟩

theorem returns (p : Table m) (h : Nat) (s : State m) (l : t≤h) :
    ∃ w, Visit m (installed p h s) t w := by
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨w,a⟩ := ih (by omega)
    obtain ⟨v,_,_,_,_,d,_⟩ := a.reached.2.advance l
    exact ⟨v,.more a d⟩

theorem report (a : Visit m (installed p h s) t w) :
    let r := iterateSource (step p) s t
    pc m w=r.pc.val ∧ w (-59)=decide (0<r.x) ∧ w (-123)=decide (r.y=0) ∧
      choice m w=exit p r ∧ (Halve.alarm.fires (run w 187) ↔ stopped p r) ∧
      (Last m w ↔ t=h) := by
  obtain ⟨l,g⟩ := a.reached
  have f := g.packet l
  refine ⟨f.pc,f.tests.1,?_,f.choice,f.halt,?_⟩
  · rw [f.tests.2]
    cases (iterateSource (step p) s t).y <;> simp
  constructor
  · intro e
    by_cases b : t=h
    · exact b
    obtain ⟨_,_,_,_,_,d,_⟩ := g.advance (by omega)
    exact False.elim (e.closed d)
  rintro rfl
  exact g.last

def sampled (m : Nat) (z : Row) :=
  ∃ t w, Visit m z t w ∧ Halve.alarm.fires (run w 187)

theorem bounded (p : Table m) (h : Nat) (s : State m) :
    sampled m (installed p h s) ↔ ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  constructor
  · rintro ⟨t,w,a,e⟩
    exact ⟨t,a.reached.1,(report a).2.2.2.2.1.mp e⟩
  rintro ⟨t,l,e⟩
  obtain ⟨w,a⟩ := returns p h s l
  exact ⟨t,w,a,(report a).2.2.2.2.1.mpr e⟩

/-- The same return observer serves every horizon. The installed
row is still finite-horizon, so the quantifier cannot be removed. -/
theorem family (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, sampled m (installed p h s) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,(bounded _ _ _).mpr ⟨k,Nat.le_refl _,e⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨t,_,e⟩ := (bounded _ _ _).mp g
  exact ⟨t,e⟩

end Rule30.Two.Grid.Mirror
