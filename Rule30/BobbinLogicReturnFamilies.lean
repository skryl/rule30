import Rule30.BobbinLogicReturnFlexible

/-! Discharging the source simulation from phase-equivalent returns.
All changed words arise on one trajectory. No normalization or update
is performed externally. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {Q : Type} {p : Q → Two.Instr Q} {r : Family Q}
variable {s : Two.Config Q} {z : State}

theorem showing.nonempty (h : Flexible p r) (g : showing r s z) : z.ones≠[] := by
  obtain ⟨u,f,m⟩ := g
  intro e
  have k := m.2.symm
  rw [e] at k
  exact Nat.ne_of_gt (powered (h _ _ f) (count s.x) (count s.y)) k.vanishes

theorem showing.next (h : Flexible p r) (g : showing r s z) (a : ¬Two.stopped p s) :
    showing r (Two.step p s) (turns z 50) := by
  obtain ⟨u,f,m⟩ := g
  obtain ⟨v,j,n⟩ := action (h _ _ f) a
  exact ⟨v,j,(m.future 50).trans n⟩

theorem showing.last (h : Flexible p r) (g : showing r s z) (a : Two.stopped p s) :
    (turns z 51).ones=[] := by
  obtain ⟨u,f,m⟩ := g
  have k := h _ _ f
  unfold Two.stopped at a
  rw [a,rule] at k
  have t := (m.future 50).trans (k.quit _ _)
  change (turn (turns z 50)).ones=[]
  exact (show Same (turns z 50).ones [] from t.2).blank (turns z 50).write

structure Invariant (p : Q → Two.Instr Q) (rel : Two.Config Q → State → Prop) : Prop where
  nonempty : ∀{s z},rel s z → z.ones≠[]
  next : ∀{s z},rel s z → ¬Two.stopped p s → rel (Two.step p s) (turns z 50)
  last : ∀{s z},rel s z → Two.stopped p s → (turns z 51).ones=[]

variable {rel : Two.Config Q → State → Prop}

theorem Invariant.continues (h : Invariant p rel) (g : rel s z)
    (a : ¬Halts (Two.step p) (Two.stopped p) s) (j : Nat) :
    rel (iterateSource (Two.step p) s j) (turns z (50*j)) := by
  induction j generalizing s z with
  | zero => exact g
  | succ j ih =>
    have f : ¬Two.stopped p s := fun e => a ⟨0,e⟩
    have b : ¬Halts (Two.step p) (Two.stopped p) (Two.step p s) := by
      rintro ⟨i,e⟩
      exact a ⟨i+1,e⟩
    rw [show 50*(j+1)=50+50*j by omega,turns.add,iterateSource]
    exact ih (h.next g f) b

theorem Invariant.correct (h : Invariant p rel) (g : rel s z) :
    drains z ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨k,e⟩
    apply Classical.byContradiction
    intro f
    have silent (m : Nat) : (turns z (k+m)).ones=[] := by
      induction m with
      | zero => exact e
      | succ m ih => rw [Nat.add_succ,turns,turn,ih]; rfl
    have q := silent (49*k)
    rw [show k+49*k=50*k by omega] at q
    exact h.nonempty (h.continues g f k) q
  rintro ⟨n,e⟩
  induction n generalizing s z with
  | zero => exact ⟨51,h.last g e⟩
  | succ n ih =>
    by_cases a : Two.stopped p s
    · exact ⟨51,h.last g a⟩
    rw [Depth.drop _ 50]
    exact ih (h.next g a) e

theorem invariant (h : Flexible p r) : Invariant p (showing r) :=
  ⟨showing.nonempty h,showing.next h,showing.last h⟩

theorem Flexible.continues (h : Flexible p r) (g : showing r s z)
    (a : ¬Halts (Two.step p) (Two.stopped p) s) (j : Nat) :
    showing r (iterateSource (Two.step p) s j) (turns z (50*j)) :=
  (invariant h).continues g a j

theorem Flexible.correct (h : Flexible p r) (g : showing r s z) :
    drains z ↔ Halts (Two.step p) (Two.stopped p) s :=
  (invariant h).correct g

def begin (u : Banks) (x y : Nat) := Energy.literal 0 (body u (count x) (count y))

theorem Flexible.source_iff (h : Flexible p r) (s : Two.Config Q) {u : Banks}
    (g : r s.pc u) :
    (∃t,line source (begin u s.x s.y) t=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt,begin,Energy.install]
  exact h.correct ⟨u,g,Alike.refl _⟩

theorem Flexible.cm2 (p : Two.CM.Table) {r : Family (Two.CM.Label p)}
    (h : Flexible (Two.CM.program p) r) (s : Two.CM.State) {u : Banks}
    (g : r (Two.CM.start p s).pc u) :
    (∃t,line source (begin u s.x s.y) t=[]) ↔ Two.CM.Terminates p s :=
  (h.source_iff (Two.CM.start p s) g).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
