import Rule30.DoubleTapeRemoteDebit

/-! A single change at the command chosen by X reverses the request
to Y. All gaps and bank widths remain unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Pent.Debit (Job)
open Pent.Rewrite.Report renaming duration → ticks
open Two.Feedback

def measured (j : Job) := index (ticks j.program)
def pin (j : Job) := j.head.site+2-site (measured j)
def edited (j : Job) := shift (shift (changed j) (-2)) (site (measured j))

theorem one (j : Job) (i : Int) :
    edited j i≠run (row j) j.date i ↔ i=pin j := by
  have g : written j (i+site (measured j)+ -2)=run (row j) j.date i := by
    rw [written,source,lab,translated,shift,measured]
    congr 1
    omega
  rw [edited,shift,shift,←g,written,Job.date,run_add,changed,contact,
    show j.head.delay=(j.head.op j.positive).date by rfl,Pent.Rewrite.Pass.one]
  change i+site (measured j)+ -2=j.head.site ↔ _
  unfold pin
  omega

theorem time (j : Job) :
    ticks j.program=j.date+Pent.Debit.Bank.rest j.head j.tail := by
  have k : j.head.delay≤j.head.time := by unfold Pent.Debit.Chunk.delay Pent.Debit.Chunk.time;omega
  rw [Job.program,Pent.Debit.Bank.duration_append,Pent.Debit.Bank.duration,
    Pent.Debit.Bank.duration,Job.date,Job.Y,Pent.Debit.Bank.time,Pent.Debit.Bank.rest]
  omega

theorem alternate (j : Job) :
    Terminal (shift (changed j) (-2)) (Pent.Debit.Bank.rest j.head j.tail)
      (!(Five.PairLatch.terminal j.y (!j.armed))) := by
  obtain ⟨_,_,l,s⟩ := Pent.Debit.Bank.resumed (switched j)
  constructor
  · rw [translated];exact l
  · rw [translated];exact s.1
  rw [translated];exact s.2

theorem room (j : Job) : index (Pent.Debit.Bank.rest j.head j.tail)≤measured j := by
  rw [measured,time]
  unfold index
  omega

theorem change (j : Job) (t : Nat) :
    First (edited j) t ↔ j.date+t=delay j.program ∧ j.armed=false ∧ Pent.Debit.value j.y=0 := by
  rw [edited,(alternate j).first (room j)]
  have e : delay j.program=j.date+date (Pent.Debit.Bank.rest j.head j.tail) (measured j) := by
    rw [measured,delay,time,date,date]
    omega
  rw [e,Nat.add_left_cancel_iff,Bool.not_eq_false',Five.PairLatch.exact_borrow]
  simp [Pent.Debit.value]

theorem change_hit (j : Job) :
    alarm.eventually (edited j) ↔ j.armed=false ∧ Pent.Debit.value j.y=0 := by
  rw [edited,(alternate j).eventually (room j),Bool.not_eq_false',Five.PairLatch.exact_borrow]
  simp [Pent.Debit.value]

theorem quiet (j : Job) (t : Nat) (l : t≤j.date) : ¬alarm.fires (run (row j) t) := by
  intro f
  have d := ((terminal j.program 0).sound (Nat.le_refl _) f).1
  rw [date,time] at d
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
