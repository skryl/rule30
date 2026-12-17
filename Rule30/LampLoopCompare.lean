import Rule30.LampLoopFlag

/-!
The comparison probes two sites on an instruction row. Across all
four settings the first gate and the second instruction date are
fixed. The second gate and the third date report the comparison.
-/
namespace Rule30.Quick.LampLoop.Flag

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Independent diagnostic settings for the register input at two
and the command flag at five. -/
def probe (u : Row) (a b : Bool) : Row := fun i =>
  if i=2 then a else if i=5 then b else u i

def matchBit (m : Option Bool) (a b : Bool) := !a && (m == some b)

/-- The next instruction starts at eight. Its result sets the
following date to sixteen or twenty-four. -/
structure Outcome (v : Row) (m : Option Bool) (a b : Bool) : Prop where
  first : Immediate v
  command : Issue.command v ↔ b=true
  second : Pace.Computes (run v 8)
  answer : Pace.answer (run v 8)=(!matchBit m a b)
  alarm : Quick.alarm.fires (run v 14) ↔ matchBit m a b=true
  copies : run v 15 1=(!matchBit m a b) ∧ run v 15 2=(!matchBit m a b)
  timing : ∀ t, 0<t → t≤Pace.gap (!matchBit m a b) →
    (Pace.clocked.fires (run v (8+t)) ↔ t=Pace.gap (!matchBit m a b))

def Compares (u : Row) : Prop :=
  ∀ a b : Bool, Outcome (probe u a b) (selector u) a b

variable {x : Nat} {u : Row}

theorem original (u : Row) : probe u (u 2) (u 5)=u := by
  funext i
  by_cases p : i=2
  · subst i
    rfl
  by_cases q : i=5
  · subst i
    rfl
  simp only [probe,if_neg p,if_neg q]

theorem Compares.actual (c : Compares u) : Outcome u (selector u) (u 2) (u 5) := by
  have p := c (u 2) (u 5)
  rw [original] at p
  exact p

private def insertBit (x k : Nat) (b : Bool) := (x ||| (2^k)) ^^^ (if b then 0 else 2^k)

private theorem written (x k : Nat) (b : Bool) (i : Nat) :
    (insertBit x k b).testBit i=if i=k then b else x.testBit i := by
  by_cases l : i=k
  · subst i
    cases b <;> simp [insertBit,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  cases b <;> simp [insertBit,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,l,Ne.symm l]

private theorem probe_state (h : Current x) (a b : Bool) :
    ∃ y, Current y ∧ probe (state 1 x) a b=state 1 y := by
  let y := insertBit (insertBit x 4 b) 1 a
  refine ⟨y,?_,?_⟩
  · unfold Current
    simp only [y,written,if_neg (by decide : (0:Nat)≠1),if_neg (by decide : (0:Nat)≠4),
      if_neg (by decide : (2:Nat)≠1),if_neg (by decide : (2:Nat)≠4),
      if_neg (by decide : (3:Nat)≠1),if_neg (by decide : (3:Nat)≠4)]
    exact h
  funext j
  by_cases neg : j≤0
  · rw [probe,if_neg (by omega),if_neg (by omega),left _ _ neg,left _ _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [probe,right,right]
  unfold y
  rw [written,written]
  simp only [show ((1:Int)+↑i=2)=(i=1) by apply propext;omega,
      show ((1:Int)+↑i=5)=(i=4) by apply propext;omega]

private theorem low (h : Current x) :
    Pace.answer (Pace.input (settle x))=(!matchBit (selector (state 1 x))
      (state 1 x 2) (state 1 x 5)) := by
  have v := (check h).2.1
  rw [show Pace.answer (Pace.input (settle x))=enable (Quick.next (settle x)) from
    (Pace.read v).2.2.trans (Pace.update v).symm]
  apply Bool.eq_iff_iff.mpr
  rw [on_iff v.1,ne_eq,selects h,Bool.not_eq_true',←Bool.not_eq_true (matchBit _ _ _),
      matchBit,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]

theorem outcome (h : Current x) :
    Outcome (state 1 x) (selector (state 1 x)) (state 1 x 2) (state 1 x 5) := by
  have a := immediate h
  have r := (check h).2.1
  have w : run (state 1 x) 8=Pace.input (settle x) := by
    rw [show 8=7+1 by decide,run_add,pass h]
    rfl
  have p : Pace.Computes (run (state 1 x) 8) := by rw [w];exact Pace.computes r
  have e : Pace.answer (run (state 1 x) 8)=(!matchBit (selector (state 1 x))
      (state 1 x 2) (state 1 x 5)) := by rw [w];exact low h
  refine ⟨a,and_iff_right a.start,p,e,?_,?_,?_⟩
  · have q := (gate_iff _ _).mp p.2.2.1
    rw [Quick.alarm,gate_iff,show 14=8+6 by decide,run_add,q.1,q.2.1,q.2.2,e]
    simp
  · rw [show 15=8+7 by decide,run_add]
    exact ⟨p.2.2.2.1.trans e,p.2.2.2.2.1.trans e⟩
  intro t l g
  rw [run_add,←e]
  exact p.2.2.2.2.2 t l (by rw [e];exact g)

theorem compare (h : Current x) : Compares (state 1 x) := by
  intro a b
  obtain ⟨y,f,q⟩ := probe_state h a b
  have p := outcome f
  rw [←q] at p
  exact p

theorem installed (a : Pace.Active x) (e : Pace.answer (Pace.input x)=true) :
    Compares (Pace.input x) := by
  rw [Pace.input,a.1.partial 1 (by decide)]
  exact compare (current a e)

end Rule30.Quick.LampLoop.Flag
