import Rule30.DoubleTapeThreeShortPhysical
import Rule30.TwoAffineTime

/-! One source instruction every 4444 ticks. A finite grid certificate
suffices for an unbounded simulation with a common stationary detector. -/
namespace Rule30.Two.Affine.Brief
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (watch)
open Short (Ready)
open Schedule (loc walk lead limit)

variable {Q : Type} {d i a b : Nat} {p : Q → Instr Q} {z : Plan Q d} {q : State} {u : Row}

def Starts (z : Plan Q d) (a b : Nat) (q : State) (u : Row) :=
  Ready u (G z) (A z a) (B z b) q (limit d a b)

theorem current (h : Starts z a b q u) (e : i≤limit d a b)
    (past : ∀ j<i, visit z a b q j≠2) :
    Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.read (run u (4444*i))=visit z a b q i :=
  (Ready.read h e).readout.trans (Short.agree _ _ _ _ _ past)

theorem signal (h : Starts z a b q u) (past : ∀ j<i, visit z a b q j≠2) :
    watch.fires (run u (4444*i)) ↔ visit z a b q i=2 := by
  rw [Ready.exact h]
  constructor
  · rintro ⟨k,_,e,g⟩
    have w := (Short.agree (G z) (A z a) (B z b) q i past).symm
    rw [show k=i by omega] at g
    exact w.trans g
  intro e
  exact ⟨i,bound past e,rfl,(Short.agree _ _ _ _ _ past).trans e⟩

inductive Rel (p : Q → Instr Q) (z : Plan Q d) : Config Q → Row → Prop
  | entry {a b q u i} (h : Starts z a b q u) (past : ∀ j<i, visit z a b q j≠2)
      (now : active z a b q i) : Rel p z (before z a b q i) (run u (4444*i))
  | finish {c w} (f : stopped p c) (g : watch.fires w) : Rel p z c w

theorem one (v : Valid p z) (h : Starts z a b q u) (past : ∀ j<i, visit z a b q j≠2)
    (now : active z a b q i) :
    Rel p z (step p (before z a b q i)) (run u (4444*(i+1))) := by
  have r := (v.progress now).2
  have e : ∀ j<i+1, visit z a b q j≠2 := by
    intro j lt
    by_cases a : j=i
    · rw [a];exact now.1
    exact past j (by omega)
  split at r
  · rename_i k
    exact .finish r ((signal h e).mpr k)
  rw [r.2]
  exact .entry h e r.1

variable {c : Config Q}

theorem Rel.ready (v : Valid p z) (h : Rel p z c u) (e : stopped p c) : watch.fires u := by
  cases h with
  | finish _ g => exact g
  | entry _ _ now => exact False.elim ((v.progress now).1 e)

theorem Rel.live (v : Valid p z) (h : Rel p z c u) (e : ¬stopped p c) :
    (∀ j<4444, ¬watch.fires (run u j)) ∧
    Rel p z (step p c) (run u 4444) := by
  cases h with
  | finish f => exact False.elim (e f)
  | @entry a b q u i h past now =>
    constructor
    · intro j lt
      rw [←run_add]
      intro g
      obtain ⟨k,_,e,_⟩ := (Ready.exact h _).mp g
      rw [show j=0 by omega,Nat.add_zero] at g
      exact now.1 ((signal h past).mp g)
    rw [←run_add,←Nat.mul_succ]
    exact one v h past now

def sim (v : Valid p z) : Realizes p watch where
  Rel := Rel p z
  finish := fun h f => ⟨0,h.ready v f⟩
  advance := by
    intro c w r f
    exact ⟨4444,by decide,(r.live v f).2,(r.live v f).1⟩

def code (z : Plan Q d) (q : State) :=
  Finish.rawEncoder
    (fun w => Short.stream (G z) (A z (w.count false)) (B z (w.count true))
      (limit d (w.count false) (w.count true)))
    (fun _ => q)
    (fun w => 11*limit d (w.count false) (w.count true)+4)

theorem prepared (z : Plan Q d) (q : State) (a b : Nat) :
    Starts z a b q ((code z q).row (Schedule.input a b)) := by
  rw [code,Finish.rawPhysical,(Schedule.counts a b).1,(Schedule.counts a b).2]
  exact Short.installed _ _ _ _ _

theorem launched (v : Valid p z) (h : Starts z a b q u) (w : (phase z 0).enabled q a b) :
    (sim v).Rel (((phase z 0).frame q).atBank a b) u :=
  Rel.entry (i:=0) h (fun _ lt => by omega) w

theorem correct (v : Valid p z) (w : (phase z 0).enabled q a b) :
    Halts (step p) (stopped p) (((phase z 0).frame q).atBank a b) ↔
      watch.eventually ((code z q).row (Schedule.input a b)) :=
  (sim v).correct (launched v (prepared z q a b) w)

theorem size (z : Plan Q d) (q : State) (a b : Nat) :
    ((code z q).data (Schedule.input a b)).length=16662+45551*limit d a b := by
  simp only [code,Finish.rawEncoder,List.length_ofFn,(Schedule.counts a b).1,(Schedule.counts a b).2]
  unfold Finish.rawSize Finish.spanLeft
  omega

theorem legitimate (v : Valid p z) (w : (phase z 0).enabled 0 a b) :
    let r := (code z 1).row (Schedule.input a b)
    (∀ j, PairTest.clear r j≠r j ↔ j= -2) ∧
    (sim v).Rel (((phase z 0).frame 0).atBank a b) (PairTest.clear r) := by
  have h := prepared z 1 a b
  exact ⟨PairTest.single h.2,launched v (Ready.edit h) w⟩

end Rule30.Two.Affine.Brief
