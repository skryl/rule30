import Rule30.DoubleLiveRouteTripleReturn

/-!
Four independent instruction tables, one for each simultaneous
test result. The same single-cell tap at the same phase supplies
all control signals, markers, branch targets and halt reports.
The installation is bounded in advance, the observer receives no
bound, operand, program, phase number or current label.
-/
namespace Rule30.Two.Grid.Triple
open Ray (Label Table State)
open Double.Live
open Mirror (place)

variable {m h t n k : Nat} {p : Program m} {s : State m} {a : Train}

def board (p : Program m) (h : Nat) (q : Label m) (x y : Nat) : Job where
  tape := shift (tape p h x y) (length m*place h 0 h h q)
  bound := extent m h
  stop i l := by simp [shift,tape,if_neg (show ¬length m*place h 0 h h q+i<extent m h by omega)]

def load (p : Program m) (h : Nat) (q : Label m) (w : List Bool) :=
  board p h q (w.count true) (w.count false)
def encoder (p : Program m) (h : Nat) (q : Label m) := encoding (load p h q)
def installed (p : Program m) (h : Nat) (s : State m) :=
  (encoder p h s.pc).row (input s.x s.y)
def observations (p : Program m) (h : Nat) (s : State m) := column (installed p h s)

theorem prepare (p : Program m) (h : Nat) (s : State m) :
    Position p h s.x s.y 0 s (observations p h s) := by
  have g := encoded (load p h s.pc) (input s.x s.y)
  rw [show load p h s.pc (input s.x s.y)=board p h s.pc s.x s.y by
    simp [load,input,List.count_replicate]] at g
  exact ⟨h,h,start_cursor h s,fun n => (g.gate n).2.2.2⟩

inductive Visit (m : Nat) (a : Train) : Nat → Nat → Prop where
  | start : Visit m a 0 0
  | more {t i d : Nat} : Visit m a t i → Jump m (block m a i) d → Visit m a (t+1) (i+d)

theorem Visit.unique (r : Visit m a t n) (u : Visit m a t k) : n=k := by
  induction r generalizing k with
  | start => cases u;rfl
  | more c d ih =>
    cases u with
    | more e f => have r := ih e;subst_vars;rw [d.unique f]

theorem Visit.progress (r : Visit m a t n) : t≤n := by
  induction r with
  | start => exact Nat.le_refl _
  | more c d ih =>
    obtain ⟨_,_,_,_,_,_⟩ := d
    omega

private theorem more (p : Program m) (s : State m) (t : Nat) :
    iterateSource (next p) s (t+1)=next p (iterateSource (next p) s t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [iterateSource,ih];rfl

theorem block_zero (m : Nat) (a : Train) : block m a 0=a := by
  funext i
  simp [block,drop]

theorem Visit.reached (r : Visit m (observations p h s) t n) :
    t≤h ∧ Position p h s.x s.y t (iterateSource (next p) s t)
      (block m (observations p h s) n) := by
  induction r with
  | start =>
    rw [block_zero]
    exact ⟨Nat.zero_le _,prepare p h s⟩
  | @more t i d c g ih =>
    obtain ⟨l,b⟩ := ih
    by_cases f : t=h
    · subst t;exact False.elim (b.last.closed g)
    obtain ⟨u,e,a'⟩ := b.advance (by omega)
    rw [g.unique e,Triple.more,block,Nat.mul_add,← drop_add]
    exact ⟨by omega,a'⟩

theorem returns (p : Program m) (h : Nat) (s : State m) (l : t≤h) :
    ∃ n, Visit m (observations p h s) t n := by
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨_,v⟩ := ih (by omega)
    obtain ⟨_,g,_⟩ := v.reached.2.advance l
    exact ⟨_,.more v g⟩

theorem report (r : Visit m (observations p h s) t n) :
    let v := iterateSource (next p) s t
    let b := block m (observations p h s) n
    label m b=v.pc.val ∧ field b 0=decide (0<v.x) ∧ field b 1=decide (0<v.y) ∧
      route m b=exit (freeze p v) v ∧ (field b 2=true ↔ done p v) ∧
      (Last m b ↔ t=h) := by
  obtain ⟨l,g⟩ := r.reached
  have f := g.packet l
  refine ⟨f.label,f.report.1,f.report.2.1,f.route,f.report.2.2,?_⟩
  constructor
  · intro e
    by_cases b : t=h
    · exact b
    obtain ⟨_,d,_⟩ := g.advance (by omega)
    exact False.elim (e.closed d)
  rintro rfl
  exact g.last

def pair (u v : Bool) := u.toNat+2*v.toNat

theorem Packet.selected {q : Label m} {u v : Bool} (g : Packet p q u v a)
    {j d : Nat} (l : j<span m) (f : d<4) :
    a (slot j d)=if d=pair u v then Triple.field a j else false := by
  rw [g _ l _ f,g.field l]
  rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with rfl|rfl|rfl|rfl <;>
    cases u <;> cases v <;> simp [pair,candidate,Lane.out]

theorem observed_at (p : Program m) (h : Nat) (s : State m) (n r : Nat) :
    block m (observations p h s) n r=run (installed p h s) (64*(length m*n+r)+55) 1 := rfl

/-- Every bit has one physically permitted lane. Each of the
three other cells is literally zero. -/
theorem physical (r : Visit m (observations p h s) t n)
    {j d : Nat} (l : j<span m) (f : d<4) :
    let v := iterateSource (next p) s t
    run (installed p h s) (64*(length m*n+slot j d)+55) 1=
      if d=pair (decide (0<v.x)) (decide (0<v.y)) then
        field (block m (observations p h s) n) j else false := by
  rw [← observed_at]
  exact (r.reached.2.packet r.reached.1).selected l f

def sampled (m : Nat) (a : Train) :=
  ∃ t n, Visit m a t n ∧ field (block m a n) 2=true

theorem bounded (p : Program m) (h : Nat) (s : State m) :
    sampled m (observations p h s) ↔ ∃ t, t≤h ∧ done p (iterateSource (next p) s t) := by
  constructor
  · rintro ⟨t,n,v,e⟩
    exact ⟨t,v.reached.1,(report v).2.2.2.2.1.mp e⟩
  rintro ⟨t,l,e⟩
  obtain ⟨n,v⟩ := returns p h s l
  exact ⟨t,n,v,(report v).2.2.2.2.1.mpr e⟩

theorem family (p : Program m) (s : State m) :
    Halts (next p) (done p) s ↔ ∃ h, sampled m (observations p h s) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,(bounded _ _ _).mpr ⟨k,Nat.le_refl _,e⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨t,_,e⟩ := (bounded _ _ _).mp g
  exact ⟨t,e⟩

end Rule30.Two.Grid.Triple
