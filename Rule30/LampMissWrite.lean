import Rule30.LampMissBudget

/-!
The launch row tells which write to inspect. Each branch accepts
either value at the same physical cell. A zero produces two ones and
a short interval. A one produces two zeros and the longer interval.
-/
namespace Rule30.Quick.LampMiss
open LampFifth (before after trial)
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def pick (b : Bool) (x : Nat) : Nat :=
  if switched b x 1 then 1 else if switched b x 3 then 3 else
  if switched b x 4 then 4 else 5

/-- The assignment is made on the sampled row. It is part of a
comparison only. The actual orbit does not use assignments. -/
def put (u : Row) (t : Nat) (a : Bool) :=
  LampTwice.set (run u t) a

/-- Both possible next physical rows, at the intervening high gate. -/
def atGate (u : Row) (t : Nat) (a : Bool) := run (put u t a) (7-t)

structure Write (u : Row) (t : Nat) (b : Bool) : Prop where
  time : slot t
  old : run u (t-1) 5=(!b)
  newBit : run u t 5=b
  same : put u t b=run u t
  stale : put u t (!b)=LampLag.restore 5 (run u (t-1)) (run u t)
  gates : ∀ d<8, ∀ c, (gate c).fires (run u d) ↔ (gate c).fires (trial u t d)
  clocks : ∀ d<8, Pace.clocked.fires (run u d) ↔ Pace.clocked.fires (trial u t d)
  actual : Output (run u 7) (b=true)
  table : ∀ a, Output (atGate u t a) (a=true)

variable {x y t : Nat} {b : Bool}

theorem picks (b : Bool) (x : Nat) : slot (pick b x) := by
  unfold pick slot
  repeat' first | split | decide

theorem picked (e : event b x=true) : switched b x (pick b x)=true := by
  simp only [event,Bool.and_eq_true,Bool.or_eq_true] at e
  unfold pick
  repeat' first | split | assumption
  rcases e.2 with ((a|a)|a)|a <;> first | contradiction | assumption

theorem selected (h : Ready x) (e : event b x=true) : Write (row x) (pick b x) b := by
  let t := pick b x
  obtain ⟨lo,hi⟩ : 1≤t ∧ t≤7 := by
    have k : slot t := picks b x
    unfold slot at k
    omega
  have w := picked e
  change switched b x t=true at w
  simp only [switched,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at w
  obtain ⟨⟨⟨⟨c,d⟩,m⟩,f⟩,r⟩ := w
  simp only [event,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨a,g⟩,_⟩ := e
  have newBit : run (row x) t 5=b := by rw [h.partial t (by omega)];exact d
  have neq := (LampFifth.change_iff h hi).mp c
  have old : run (row x) (t-1) 5=(!b) := by
    rw [←newBit]
    cases q : run (row x) t 5 <;> cases p : run (row x) (t-1) 5 <;> simp_all
  have same : put (row x) t b=run (row x) t := by
    rw [put,←newBit,LampTwice.unchanged]
  have stale : put (row x) t (!b)=LampFifth.copy (row x) 5 t := by
    rw [put,LampTwice.changed _ _ (by rw [←old];exact neq)];rfl
  have atTrue : Output (run (row x) 7) (b=true) := by
    have z : (gate true).fires (run (row x) 7) :=
      (h.gates true 0 7 (by decide)).mpr ⟨rfl,a⟩
    exact (LampTwice.output z h.pass ⟨h.next,a⟩).iff (by rw [g])
  have rev := LampLag.active f
  refine ⟨picks b x,old,newBit,same,?_,?_,?_,atTrue,?_⟩
  · rw [stale]
    exact (LampLag.restore_ne _ _ _ (Ne.symm neq)).symm
  · exact fun _ l => LampFifth.gateBefore h hi l m (rev.2.trans a.symm)
  · exact fun _ l => LampFifth.clockBefore h hi l lo
  intro v
  by_cases q : v=b
  · rw [q,atGate,same,←run_add,show t+(7-t)=7 by omega]
    exact atTrue
  have z : v=(!b) := by cases v <;> cases b <;> simp_all
  rw [z,atGate,stale]
  have act := ((LampFifth.first_iff h 4 hi).mpr ⟨m,f⟩).1
  have u := LampFifth.pass h 4 hi m
  rw [show 8-t=7-t+1 by omega,run] at u
  exact (LampTwice.output act u rev).iff (by rw [r])

end Rule30.Quick.LampMiss
