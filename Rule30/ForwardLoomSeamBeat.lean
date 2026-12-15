import Rule30.ForwardLoomSeamLoop

/-! A single site has a compulsory beat at every odd tick. Until
the first issue of 11, all beats are high regardless of the data.
The next beat goes low on that issue. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def beat (x : Row) (j : Nat) := run x (2*j+1) 0
def broken (x : Row) := ∃j,beat x j=false
def Missing (x : Row) (j : Nat) := beat x j=false ∧ ∀i<j,beat x i=true

inductive Rhythm : Word → Prop where
  | ender : Rhythm []
  | pair {cs : Word} (b : Bool) : Rhythm cs → Rhythm (b::true::cs)

theorem cadence (w : Word) : Rhythm (script w) := by
  have d (b : Bool) {s : Word} (h : Rhythm s) : Rhythm (op 3++frame b++s) :=
    .pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ h)))))))))
  induction w with
  | nil => exact d true .ender
  | cons b w ih => rw [shape,restBits,←List.append_assoc];exact d b ih

def Clocked (x : Row) := ∃b cs v,Rhythm cs ∧ x=cell (b::true::cs) v

theorem clock_from {cs : Word} (v : Nat) (h : Rhythm cs) : Clocked (cell cs v) := by
  cases h with
  | pair b p => exact ⟨b,_,v,p,rfl⟩
  | ender =>
    have g : tape []=tape (op 5++op 3) := Watched.Control.expose []
    rw [cell,g]
    exact ⟨false,[true,true,true,true,false,true,true,true],v,
      .pair _ (.pair _ (.pair _ (.pair _ .ender))),rfl⟩

variable {x : Row}

theorem Clocked.next (h : Clocked x) :
    (run x 1 0=false ↔ alarm.fires x) ∧
      (¬alarm.fires x → Clocked (run x 2)) := by
  obtain ⟨b,cs,v,g,rfl⟩ := h
  constructor
  · rw [alarm_iff]
    change localRule (localRule true b false) b (v.testBit 0)=false ↔ b=false ∧ v.testBit 0=true
    cases b <;> cases (v.testBit 0) <;> decide
  intro a
  have u : b=false → v.testBit 0=false := by
    intro e
    exact Bool.eq_false_iff.mpr (fun l => a ((alarm_iff _).mpr ⟨e,l⟩))
  have firstStep := Gap.single (tape (true::cs)) b v u
  have secondStep := Gap.single (tape cs) true (tick b v) (by simp)
  have t : run (cell (b::true::cs) v) 2=cell cs (tick true (tick b v)) :=
    (firstStep.trans secondStep).eq
  rw [t]
  exact clock_from _ g

theorem Clocked.preserves (h : Clocked x) (j : Nat)
    (g : ∀i<j,¬alarm.fires (run x (2*i))) : Clocked (run x (2*j)) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih fun i l => g i (by omega)).next.2 (g _ (by omega))

theorem Clocked.pulse (h : Clocked x) (j : Nat)
    (g : ∀i<j,¬alarm.fires (run x (2*i))) :
    beat x j=false ↔ alarm.fires (run x (2*j)) := by
  rw [beat,run_add]
  exact (h.preserves j g).next.1

private theorem high_of_ne {b : Bool} : (b=false→False) → b=true := by cases b <;> simp

theorem Clocked.mark (h : Clocked x) {j : Nat} (g : Watched.Control.First x (2*j)) :
    Missing x j := by
  constructor
  · exact (h.pulse j fun i l => g.2 _ (by omega)).mpr g.1
  intro i l
  apply high_of_ne
  exact fun e =>
    g.2 _ (by omega) ((h.pulse i fun k m => g.2 _ (by omega)).mp e)

theorem Clocked.intact (h : Clocked x) (e : ¬alarm.eventually x) (j : Nat) :
    beat x j=true := by
  apply high_of_ne
  intro z
  exact e ⟨_,(h.pulse j fun _ _ t => e ⟨_,t⟩).mp z⟩

theorem stationary (w : Word) : Clocked (seed w) := clock_from 106 (cadence w)

end Rule30.ForwardLoom.Seam
