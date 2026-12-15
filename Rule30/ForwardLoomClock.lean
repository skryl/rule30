import Rule30.ForwardLoomPaired

/-!
Forty-seven ordinary ticks per command through the first report.
The Simulation relation below synchronizes the observation trace.
It need not recover a tape from a row. In fact different silent tapes
can give exactly the same bi-infinite row.
-/
namespace Rule30.ForwardLoom.Corridor
open Latch.Cyclic (target State runSource advance)
open CTS (next)

def detector : Detector where
  start := -6
  pattern := [true,false,false,false,true,false,true]
  nonempty := by decide

theorem literal (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ spatial x t := by
  have q : ∀ i : Fin 7, detector.pattern.get i=(81:Nat).testBit i.val := by decide
  constructor
  · intro h i
    rw [←q,show (↑i.val:Int)-6=detector.start+↑i.val by change _=(-6:Int)+_;omega]
    exact h i
  intro h i
  rw [q,←h]
  congr 1

theorem clock (m k : Nat) : date m k=47*(command m k+1) := by
  dsimp [date,command]
  omega

theorem alternatives (w : Word) :
    (∀ t, ¬marks w t ∧ ¬spatial (machine.row w) t ∧ ¬temporal (machine.row w) t) ∨
    ∃ q, First (marks w) q ∧ Both (machine.row w) (47*(q+1)) := by
  rcases split w with e|⟨k,h⟩
  · left
    intro t
    rw [blank w e.low]
    exact ⟨e.never t,silence t⟩
  right
  exact ⟨command (count w) k,h.generated,by rw [←clock];exact h.alarm⟩

theorem First.unique {P : Nat → Prop} {i j : Nat} (h : First P i) (g : First P j) :
    i=j := by
  have : ¬j<i := fun e => h.2 j e g.1
  have : ¬i<j := fun e => g.2 i e h.1
  omega

theorem exact_date (w : Word) (t : Nat) :
    let alarm := ∃ q, First (marks w) q ∧ t=47*(q+1)
    (First (spatial (machine.row w)) t ↔ alarm) ∧
    (First (temporal (machine.row w)) t ↔ alarm) := by
  dsimp only
  rcases alternatives w with e|⟨q,h,y⟩
  · have no : ¬∃ p, First (marks w) p ∧ t=47*(p+1) := by
      rintro ⟨p,z,_⟩
      exact (e p).1 z.1
    exact ⟨⟨fun f => False.elim ((e t).2.1 f.1),fun f => False.elim (no f)⟩,
      ⟨fun f => False.elim ((e t).2.2 f.1),fun f => False.elim (no f)⟩⟩
  have time : (∃ p, First (marks w) p ∧ t=47*(p+1)) → t=47*(q+1) := by
    rintro ⟨p,u,e⟩
    rw [e,u.unique h]
  exact ⟨⟨fun f => ⟨q,h,f.unique y.1⟩,fun f => by rw [time f];exact y.1⟩,
    ⟨fun f => ⟨q,h,f.unique y.2⟩,fun f => by rw [time f];exact y.2⟩⟩

theorem exact_halt (w : Word) :
    (detector.eventually (machine.row w) ↔ Halts next target.marked (source w)) ∧
    ((∃ t, temporal (machine.row w) t) ↔ Halts next target.marked (source w)) := by
  rcases alternatives w with e|⟨q,h,y⟩
  · have no : ¬Halts next target.marked (source w) := by
      rintro ⟨i,g⟩
      exact (e i).1 g
    refine ⟨⟨?_,fun g => False.elim (no g)⟩,⟨?_,fun g => False.elim (no g)⟩⟩
    · rintro ⟨i,g⟩
      exact False.elim ((e i).2.1 ((literal _ _).mp g))
    rintro ⟨i,g⟩
    exact False.elim ((e i).2.2 g)
  exact ⟨⟨fun _ => ⟨q,h.1⟩,fun _ => ⟨_,(literal _ _).mpr y.1.1⟩⟩,
    ⟨fun _ => ⟨q,h.1⟩,fun _ => ⟨_,y.2.1⟩⟩⟩

/-- This is synchronization at a fixed rate, with no physical
queue decoder. It compares the two runs up to their first alarms. -/
def aligned (c : State) (x : Row) : Prop :=
  ∃ w i, c=runSource (source w) i ∧ x=run (machine.row w) (47*i) ∧
    ∀ j<i, ¬marks w j

theorem init (w : Word) : aligned (source w) (machine.row w) :=
  ⟨w,0,rfl,rfl,fun j hj => by omega⟩

theorem finish {c : State} {x : Row} (h : aligned c x) (g : target.marked c) :
    detector.fires (run x 47) := by
  obtain ⟨w,i,rfl,rfl,f⟩ := h
  rw [←run_add,literal,←Nat.mul_succ]
  exact ((exact_date w _).1.mpr ⟨i,⟨g,f⟩,rfl⟩).1

theorem advance_clock {c : State} {x : Row} (h : aligned c x) (g : ¬target.marked c) :
    aligned (next c) (run x 47) ∧ ∀ j<47, ¬detector.fires (run x j) := by
  obtain ⟨w,i,rfl,rfl,f⟩ := h
  have e (j : Nat) (hj : j<i+1) : ¬marks w j := by
    by_cases l : j<i
    · exact f j l
    rw [show j=i by omega]
    exact g
  constructor
  · refine ⟨w,i+1,?_,?_,e⟩
    · rw [advance];rfl
    rw [←run_add,Nat.mul_succ]
  intro j hj
  rw [←run_add,literal]
  rcases alternatives w with n|⟨q,h,y⟩
  · exact (n _).2.1
  have : ¬q<i+1 := fun b => e q b h.1
  exact y.1.2 _ (by omega)

def synchronized : Simulation next target.marked detector where
  Rel := aligned
  finish h g := ⟨47,finish h g⟩
  advance h g := ⟨47,by decide,advance_clock h g⟩

end Rule30.ForwardLoom.Corridor
