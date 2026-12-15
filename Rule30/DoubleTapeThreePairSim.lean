import Rule30.DoubleTapeThreePairStep

/-! Positive-delay simulation of every paired-access table. The
source control selects the instruction order. The Rule 30 strip
always applies the three maps in X,Y,X order. The relation uses
the first two maps for the intermediate checkpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

namespace Machine
open Schedule (loc limit)

variable {d i a b : Nat} {p : Plan d} {q : State} {u : Row}

def Starts (p : Plan d) (a b : Nat) (q : State) (u : Row) :=
  Ready u (G p) (A p a) (B p b) q (limit d a b)

theorem trace (h : Starts p a b q u) (t : Nat) :
    watch.fires (run u t) ↔ ∃ i, i≤limit d a b ∧ t=9292*i ∧ visit p a b q i=2 :=
  Ready.exact h t

theorem current (h : Starts p a b q u) (e : i≤limit d a b) :
    Three.read (run u (9292*i))=visit p a b q i := (Ready.read h e).readout

theorem quiet (h : Starts p a b q u) (v : visit p a b q i≠2) (t : Nat) (lt : t<9292) :
    ¬watch.fires (run u (9292*i+t)) := by
  rw [trace h]
  rintro ⟨j,_,_,g⟩
  exact v (by rwa [show i=j by omega])

inductive Rel (p : Plan d) : Config (Label d) → Row → Prop
  | entry {a b q u i} (h : Starts p a b q u) (past : ∀ j<i, visit p a b q j≠2) :
      Rel p (before p a b q i) (run u (9292*i))
  | carry {a b q u i} (h : Starts p a b q u) (past : ∀ j≤i, visit p a b q j≠2) :
      Rel p (mid p a b q i) (run u (9292*i+6464))

def sim (p : Plan d) : Realizes (table p) watch where
  Rel := Rel p
  finish := by
    intro c z r f
    cases r with
    | entry h past =>
      have e := done.mp f
      refine ⟨0,?_⟩
      rw [←run_add,Nat.add_zero,trace h]
      exact ⟨_,bound past e,rfl,e⟩
    | carry => exact False.elim (live f)
  advance := by
    intro c z r f
    cases r with
    | @entry a b q u i h past =>
      have v := mt done.mpr f
      refine ⟨6464,by decide,?_,?_⟩
      · rw [←run_add,first v]
        refine Rel.carry h ?_
        intro j le
        by_cases g : j=i
        · rwa [g]
        exact past j (by omega)
      intro t lt
      rw [←run_add]
      exact quiet h v _ (by omega)
    | @carry a b q u i h past =>
      have e := past i (Nat.le_refl _)
      refine ⟨2828,by decide,?_,?_⟩
      · rw [←run_add,show 9292*i+6464+2828=9292*(i+1) by omega,second e]
        exact Rel.entry h (fun j g => past j (by omega))
      intro t lt
      rw [←run_add,Nat.add_assoc]
      exact quiet h e _ (by omega)

def code (p : Plan d) (q : State) :=
  Finish.rawEncoder
    (fun w => stream (G p) (A p (w.count false)) (B p (w.count true))
      (limit d (w.count false) (w.count true)))
    (fun _ => q)
    (fun w => 23*limit d (w.count false) (w.count true)+4)

theorem prepared (p : Plan d) (q : State) (a b : Nat) :
    Starts p a b q ((code p q).row (Schedule.input a b)) := by
  rw [code,Finish.rawPhysical,(Schedule.counts a b).1,(Schedule.counts a b).2]
  exact installed _ _ _ _ _

theorem launched (h : Starts p a b q u) :
    (sim p).Rel ⟨.ready (loc d 0) q,a,b⟩ u :=
  Rel.entry (i:=0) h (fun _ lt => by omega)

theorem correct (p : Plan d) (q : State) (a b : Nat) :
    Halts (Two.step (table p)) (stopped (table p)) ⟨.ready (loc d 0) q,a,b⟩ ↔
      watch.eventually ((code p q).row (Schedule.input a b)) :=
  (sim p).correct (launched (prepared p q a b))

theorem size (p : Plan d) (q : State) (a b : Nat) :
    ((code p q).data (Schedule.input a b)).length=16662+95243*limit d a b := by
  simp only [code,Finish.rawEncoder,List.length_ofFn,(Schedule.counts a b).1,(Schedule.counts a b).2]
  unfold Finish.rawSize Finish.spanLeft
  omega

end Machine

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
