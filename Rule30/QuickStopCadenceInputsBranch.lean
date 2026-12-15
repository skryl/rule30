import Rule30.QuickStopCadenceInputsEdit

/-! Three separate copies test a change of the first write bit.
The altered contact selects the complementary branch and the
later ordinary orbit implements every subsequent source step. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word Cfg before)

inductive Trial where | startLoop | grow | shrink

def left : Trial → Bool
  | .startLoop => false
  | _ => true
def high : Trial → Bool
  | .shrink => true
  | _ => false

def initial (e : Trial) := board (left e) (high e) (high e) (left e)
def word (e : Trial) : Word := [left e, !(high e), high e, left e]
def altered (e : Trial) := Triplet.flip (run (initial e) 30) 30
def after (e : Trial) := run (altered e) 14

def origin (e : Trial) := pack (left e) (high e) (high e) (left e)
def first (e : Trial) := advance (advance (origin e))
def mid (e : Trial) := push (first e) 3
def endIndex : Trial → Fin 28
  | .startLoop => 5
  | .grow => 8
  | .shrink => 17

theorem firstRow (e : Trial) : run (initial e) 22=seedRow (first e) := by
  have q : Triplet.check (origin e)=true ∧ Triplet.check (advance (origin e))=true := by
    cases e <;> decide +kernel
  change run (seedRow (origin e)) 22=_
  rw [show 22=11+11 by decide,run_add,Triplet.replay q.1,Triplet.replay q.2]
  rfl

theorem atThirty (e : Trial) : altered e=changed (seedRow (first e)) := by
  rw [altered,show 30=22+8 by decide,run_add,firstRow]
  rfl

theorem one (e : Trial) (i : Int) :
    altered e i≠run (initial e) 30 i ↔ i=30 := Triplet.unique _ _ _

theorem restoreNext (e : Trial) : after e=seedRow (advance (mid e)) := by
  have p : Primed (seedRow (first e)) := Port.init (by cases e <;> decide +kernel)
  have q : Triplet.check (mid e)=true := by cases e <;> decide +kernel
  rw [after,atThirty,show 14=3+11 by decide,run_add,restore p]
  exact Triplet.replay q

theorem rejoin (e : Trial) :
    Rel 7 (stateAt (word e) 2) (after e) := by
  rw [restoreNext]
  apply sound (i:=endIndex e)
  cases e <;> decide +kernel

theorem target (e : Trial) : ¬Halts CTS.next CTS.halted (start (word e)) := by
  apply never
  cases e <;> decide

theorem noStop (e : Trial) :
    ¬Halts CTS.next CTS.halted (stateAt (word e) 2) := by
  rintro ⟨j,h⟩
  exact target e ⟨j+2,h⟩

theorem selector (e : Trial) :
    altered e 3=true ∧ head (altered e)=(!high e) ∧ append (altered e)=(!high e) := by
  have u : run (initial e) 30 3=true :=
    (inspect (load (left e) (high e) (high e) (left e)) (j:=1)
      (fun j l => fourth _ _ _ _ _ (by omega))).2.2
  have v : run (initial e) 30 30=high e :=
    (outputs (left e) (high e) (high e) (left e)).2.1
  simp [head,append,altered,Triplet.flip,u,v]

end Rule30.Quick.Stop.Free.Port.Cadence.Independent
