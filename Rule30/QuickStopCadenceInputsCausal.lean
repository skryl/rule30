import Rule30.QuickStopCadenceInputsBranch
import Rule30.QuickStopTandemAlarm

/-! The immediate external tape changes only at its head. The
target branch's next state is reached by tick 44 and all its later
steps are certified. An altered all-zero run never breaks the clock. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word before)

theorem witness (e : Trial) :
    next (altered e)=port (stateAt (word e) 2) (after e) := by
  rw [next,(selector e).1,port,after,←run_add]
  cases e <;> rfl

theorem filled (e : Trial) :
    tape (altered e)=[!high e,high e,left e] ∧
    tape (next (altered e))=([high e,left e] ++ if high e then [] else [false,true]) := by
  have v := rejoin e
  have e0 : empty (altered e)=false := by
    rw [empty,(selector e).1,show delayToTest true=14+10 by decide,run_add]
    exact ((v.forever (noStop e)).1 10).trans (by decide)
  constructor
  · rw [tape,show 9=8+1 by decide,read,if_neg (by rw [e0];decide)]
    simp only [witness,v.extend.reconstruct,(selector e).2.1,(selector e).2.2]
    cases e <;> rfl
  rw [witness,tape,v.extend.extend.reconstruct]
  cases e <;> rfl

theorem compare (e : Trial) :
    tape (run (initial e) 30)=[high e,high e,left e] ∧
    tape (altered e)=[!high e,high e,left e] ∧
    append (run (initial e) 30)=high e ∧ append (altered e)=(!high e) := by
  have g := (inspect (load (left e) (high e) (high e) (left e)) (j:=1)
    (fun _ l => fourth _ _ _ _ _ (by omega))).1
  refine ⟨g.trans ?_,(filled e).1,(outputs (left e) (high e) (high e) (left e)).2.2.2.2.1,
    (selector e).2.2⟩
  cases e <;> rfl

def experiment (e : Trial) (t : Nat) :=
  if t<30 then run (initial e) t else run (altered e) (t-30)

theorem quiet (e : Trial) :
    (∀ t,experiment e t 3=idle t) ∧ ∀ t,¬Tandem.alarm (experiment e) t := by
  have early (t : Nat) (l : t<44) : run (initial e) t 3=idle t := by
    cases e
    · exact (halted false false).1 t (by omega)
    · exact (forever true false false true (by decide)).1 t
    exact (forever true true true true (by decide)).1 t
  have q (t : Nat) : experiment e t 3=idle t := by
    rw [experiment]
    split
    · exact early t (by omega)
    by_cases h : t<44
    · have v : altered e=changed (run (initial e) 22) := by
        rw [firstRow,atThirty]
      rw [v,shielding _ _ (by omega),←run_add,show 22+(8+(t-30))=t by omega]
      exact early t h
    rw [show t-30=14+(t-44) by omega,run_add]
    have s := ((rejoin e).forever (noStop e)).1 (t-44)
    rw [after] at s
    rw [s,idle,idle,show (t-44)%11=t%11 by omega]
  exact ⟨q,fun t => Tandem.quiet (fun i _ => q i)⟩

theorem veto :
    (∀ t,reports (initial .startLoop) t ↔ t=120) ∧
    (∀ t,experiment .startLoop t 3=idle t) ∧
    ∀ t,¬Tandem.alarm (experiment .startLoop) t :=
  ⟨(halted false false).2,quiet .startLoop⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Independent
