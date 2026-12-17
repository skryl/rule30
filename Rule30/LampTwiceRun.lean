import Rule30.LampTwiceControl

/-!
Two successive writes to the same cell. A substitution at the first
write changes which physical comparison the later gate performs.
A substitution at the second write changes the bit being compared.
Each setting is made on its own copy of the trajectory.
-/
namespace Rule30.Quick.LampTwice

open LampFifth (before after recovery trial)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Choose a diagnostic date before the write. A high pair uses
six queries at tick two. A low pair uses four on the initial row. -/
def choose (u : Row) :=
  if u 1 then
    let v := run u 2
    pick (v 2) (v 3) (v 5) (v 6) (v 8) (v 10)
  else recovery (u 4) (u 5) (u 6) (u 8)

theorem dates (u : Row) :
    (u 1=true ∧ (choose u=3 ∨ choose u=4 ∨ choose u=5 ∨ choose u=7)) ∨
    (u 1=false ∧ (choose u=1 ∨ choose u=3 ∨ choose u=4 ∨ choose u=7)) := by
  cases e : u 1
  · right;refine ⟨rfl,?_⟩
    simp [choose,e,recovery]
    repeat' first | split | decide
  left;refine ⟨rfl,?_⟩
  simp [choose,e,pick]
  repeat' first | split | decide

theorem range (u : Row) : 1≤choose u ∧ choose u≤7 := by
  rcases dates u with ⟨_,p⟩|⟨_,p⟩ <;> omega

theorem chosen {x : Nat} (h : Ready x) : choose (row x)=schedule x := by
  rw [choose,h.partial 2 (by decide)];rfl

def first (u : Row) := run u (choose u) 5
def second (u : Row) := run u 15 5

/-- The copied trajectory after assigning a to the first write. -/
def path (u : Row) (a : Bool) (d : Nat) : Row :=
  if d<choose u then run u d else run (set (run u (choose u)) a) (d-choose u)

theorem normal (u : Row) (d : Nat) : path u (first u) d=run u d := by
  rw [path,first,unchanged]
  split
  · rfl
  rw [←run_add,show choose u+(d-choose u)=d by omega]

theorem other (u : Row) (a : Bool) (e : a≠first u) (d : Nat) :
    path u a d=trial u (choose u) d := by
  rw [path,changed _ _ (Ne.symm e)]
  rfl

/-- The second assignment is made on the gate row itself. Both
assignments use the same physical coordinate, site five. -/
def experiment (u : Row) (a b : Bool) := set (path u a 15) b

/-- All earlier gate and instruction tests and both intervening
writes are unchanged. Only the first assignment controls whether
the later comparison is enabled. -/
structure Route (u : Row) (a : Bool) : Prop where
  gates : ∀ d≤15, ∀ b, (gate b).fires (run u d) ↔ (gate b).fires (path u a d)
  clocks : ∀ d≤15, Pace.clocked.fires (run u d) ↔ Pace.clocked.fires (path u a d)
  copies : ∀ i : Int, i=1 ∨ i=2 → run u 8 i=path u a 8 i
  arm : armed (path u a 15)=true ↔ a=first u
  table : ∀ b, Output (experiment u a b) (a=first u ∧ b=second u)

structure Pair (u : Row) : Prop where
  firstChanged : run u (choose u-1) 5≠first u
  secondChanged : run u 14 5≠second u
  saved : run u 15 4=run u 14 5
  actual : warning (run u 15)
  control : ∀ a, Route u a

variable {x : Nat}

theorem actual (h : Ready x) (p : mark (Quick.next (Quick.next x))=true) :
    warning (run (row x) 15) := by
  rw [show 15=8+7 by decide,run_add,h.pass]
  exact (pulse h.next).mpr p

private theorem trueRoute (h : Ready x) (q : warning (run (row x) 15)) :
    Route (row x) (first (row x)) := by
  refine ⟨fun d _ _ => by rw [normal],fun d _ => by rw [normal],
    fun _ _ => by rw [normal],?_,?_⟩
  · rw [normal];exact iff_of_true q.1.2 rfl
  intro b
  rw [experiment,normal]
  apply (compare h 15 q.1 b).iff
  have e := (saved h q.1).2.2
  rw [←e,second]
  have n := q.2
  cases a : run (row x) 15 4 <;> cases c : run (row x) 15 5 <;>
    cases b <;> simp_all

private theorem falseRoute (h : Ready x) (p : mark (Quick.next (Quick.next x))=true)
    (a : Bool) (neq : a≠first (row x)) : Route (row x) a := by
  let t := choose (row x)
  let y := after x 4 t
  have z : clear x t=true := by rw [show t=schedule x from chosen h];exact every h p
  rw [clear,Bool.and_eq_true,Bool.not_eq_true'] at z
  have d := z.1
  simp only [LampFifth.valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at d
  obtain ⟨⟨⟨⟨⟨⟨_,m⟩,zero⟩,one⟩,k⟩,b⟩,_⟩ := d
  have r : Ready y := by
    refine ⟨one.trans zero.symm,?_⟩
    intro g
    rw [←zero,show (after x 4 t).testBit 0=false from g,Bool.false_or,Bool.not_eq_true'] at k
    exact k
  have w : LampFifth.Together (Quick.next x) y :=
    ⟨h.next,r,zero.symm,(LampLoop.pair h.next.next ((LampNand.zero_iff _).mpr p)).1,
      (LampLag.active b).2⟩
  obtain ⟨l,u⟩ : 1≤t ∧ t≤7 := range (row x)
  have atGate : path (row x) a 15=run (row y) 7 := by
    rw [other _ _ neq,LampFifth.afterRow h u (by decide) m]
  have closed : armed (run (row y) 7)=false := by
    rw [r.partial 7 (by decide)]
    exact z.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n v g
    rw [other _ _ neq]
    by_cases e : n<8
    · exact LampFifth.gateBefore h u e m zero g
    rw [LampFifth.realRow h (by omega),LampFifth.afterRow h u (by omega) m]
    exact w.gate g (by omega)
  · intro n v
    rw [other _ _ neq]
    by_cases e : n<8
    · exact LampFifth.clockBefore h u e l
    rw [LampFifth.realRow h (by omega),LampFifth.afterRow h u (by omega) m]
    exact w.clock (by omega)
  · intro i e
    rw [other _ _ neq,LampFifth.afterRow h u (by decide) m,h.pass]
    exact (w.writes i e).1
  · rw [atGate,closed]
    exact iff_of_false (by decide) neq
  intro c
  rw [experiment,atGate]
  have g : (gate true).fires (run (row y) 7) :=
    (r.gates true 0 7 (by decide)).mpr ⟨rfl,w.other⟩
  apply (response r g c).iff
  simp [closed,neq]

theorem pair (h : Ready x) (p : mark (Quick.next (Quick.next x))=true) :
    Pair (row x) := by
  have d := every h p
  rw [←chosen h,clear,Bool.and_eq_true] at d
  have f := d.1
  simp only [LampFifth.valid,Bool.and_eq_true] at f
  have e := (LampFifth.change_iff h (range (row x)).2).mp f.1.1.1.1.1.1
  have q := actual h p
  have b := (saved h q.1).2.2
  refine ⟨Ne.symm e,?_,b,q,?_⟩
  · change run (row x) (15-1) 5≠run (row x) 15 5
    rw [←b];exact q.2
  intro a
  by_cases c : a=first (row x)
  · rw [c];exact trueRoute h q
  exact falseRoute h p a c

end Rule30.Quick.LampTwice
