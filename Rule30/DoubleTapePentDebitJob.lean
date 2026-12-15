import Rule30.DoubleTapePentDebitReport
import Rule30.DoubleTapePentRewriteReportCode

/-!
A live X test arms the Y operation. A positive test and a zero test
differ only in the initial polarity of the first pending Y command.
All operand data and later commands are loaded independently of the
result of the test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
open Two.Feedback
open Five.PairLatch (terminal exact_borrow)
open Five.Tandem (subtract)
open Rewrite (Signal active)
set_option Elab.async false

structure Job where
  X : List Chunk
  head : Chunk
  tail : List Chunk
  positive : Bool

namespace Job

def Y (j : Job) := j.head::j.tail
def program (j : Job) := Bank.program false j.X++Bank.program j.positive j.Y
def row (j : Job) := Rewrite.Report.install j.program 0
def short (j : Job) := Bank.short j.X ∧ Bank.short j.Y
def x (j : Job) := Bank.bits j.X
def y (j : Job) := Bank.bits j.Y
def nonzero (j : Job) := decide (value j.x≠0)
def armed (j : Job) := enable j.positive j.nonzero
def arrival (j : Job) := run j.row (Bank.time j.X)
def date (j : Job) := Bank.time j.X+j.head.delay
def written (j : Job) := run j.row j.date
def changed (j : Job) := (j.head.op j.positive).change j.arrival
def alarmTime (j : Job) := Bank.time j.X+Bank.time j.Y+6566

theorem positive_case (j : Job) :
    j.armed=true ↔ if j.positive then value j.x≠0 else value j.x=0 := by
  unfold armed enable nonzero
  cases j.positive <;> simp

theorem borrow (j : Job) : (!(Bank.borrow j.X false false))=j.nonzero := by
  simp [Bank.borrow,exact_borrow,enable,nonzero,x,value]

theorem initial (j : Job) :
    Down j.row (Bank.load false j.X
      (Bank.load j.positive j.Y (Rewrite.Report.path []))) ∧ Signal j.row false := by
  have a := Rewrite.Report.start j.program 0
  have r := a.1
  rw [program,Bank.path,←List.append_nil (Bank.program j.positive j.Y),Bank.path,List.append_nil] at r
  exact ⟨r,Rewrite.signal a.2⟩

theorem live (j : Job) :
    Bank.source j.row j.X=j.x ∧ Bank.result j.row j.X=subtract j.x true ∧
    Down j.arrival ((j.head.op j.positive).make
      (Bank.load false j.tail (Rewrite.Report.path []))) ∧ Signal j.arrival j.nonzero := by
  have t := Bank.carry j.initial.1 j.initial.2 (fun _ => rfl)
  rw [borrow] at t
  exact t

theorem selects (j : Job) :
    j.head.Trace j.written (Bank.load false j.tail (Rewrite.Report.path [])) j.armed := by
  rw [written,date,run_add]
  exact Chunk.natural (u:=j.head) (d:=j.positive) j.live.2.2.1 j.live.2.2.2

theorem command (j : Job) (n : Nat) (h : n≤j.head.gap) :
    run j.arrival n (-4-2*j.head.gap+n)=j.positive ∧
      Signal (Rewrite.wait j.arrival n) j.nonzero ∧
      ∀ a : Int, -4-2*j.head.gap+n<a → a< -2-n → run j.arrival n a=false :=
  Chunk.command (u:=j.head) (d:=j.positive) j.live.2.2.1 j.live.2.2.2 n h

theorem edited (j : Job) :
    j.head.Trace j.changed (Bank.load false j.tail (Rewrite.Report.path [])) (!j.armed) :=
  Chunk.altered (u:=j.head) (d:=j.positive) j.live.2.2.1 j.live.2.2.2

theorem one (j : Job) (a : Int) : j.changed a≠j.written a ↔ a=j.head.site := by
  rw [written,date,run_add]
  exact Rewrite.Pass.one (j.head.op j.positive) j.arrival a

theorem effect (j : Job) :
    j.written j.head.site=(!j.armed) ∧ j.changed j.head.site=j.armed ∧
    Bank.raw j.head j.tail j.written=j.y ∧ Bank.raw j.head j.tail j.changed=j.y ∧
    Bank.updated j.head j.tail j.written=subtract j.y j.armed ∧
    Bank.updated j.head j.tail j.changed=subtract j.y (!j.armed) := by
  obtain ⟨a,b,_⟩ := Bank.resumed j.selects
  obtain ⟨c,d,_⟩ := Bank.resumed j.edited
  exact ⟨j.selects.bit,by rw [j.edited.bit,Bool.not_not],a,c,b,d⟩

theorem different (j : Job) (p : j.y≠[]) :
    Bank.updated j.head j.tail j.written≠Bank.updated j.head j.tail j.changed := by
  rw [j.effect.2.2.2.2.1,j.effect.2.2.2.2.2]
  cases h : j.y with
  | nil => contradiction
  | cons d w =>
    have e : (d ^^ j.armed)≠(d ^^ !j.armed) := by
      cases d <;> cases j.armed <;> decide
    exact fun g => e (List.cons.inj g).1

theorem fit (j : Job) (h : j.short) : Rewrite.Report.fits j.program :=
  Bank.joined (Bank.fit h.1 false) (Bank.fit h.2 j.positive)

theorem pulse (j : Job) (h : j.short) (t : Nat) :
    Pent.Report.alarm.fires (run j.row t) ↔
      t=j.alarmTime ∧ j.armed=true ∧ value j.y=0 := by
  rw [row,Rewrite.Report.pulse _ _ (j.fit h),program,Bank.duration_append,
    Bank.duration,Bank.duration]
  have a := Bank.active_result j.X false 0 (fun _ => rfl)
  change active _=(!Bank.borrow j.X false false) at a
  rw [j.borrow] at a
  unfold Rewrite.Report.result
  rw [List.foldl_append]
  change _ ∧ Rewrite.Report.result (Bank.program j.positive j.Y) (Rewrite.Report.result (Bank.program false j.X) 0)=0 ↔ _
  rw [Bank.criterion j.Y j.positive _ (by simp [Y]),a]
  rfl

theorem altered_pulse (j : Job) (h : j.short) (t : Nat) :
    Pent.Report.alarm.fires (run j.changed t) ↔
      j.date+t=j.alarmTime ∧ j.armed=false ∧ value j.y=0 := by
  rw [Bank.exact j.edited h.2 t]
  have a : j.head.delay≤j.head.time := by unfold Chunk.delay Chunk.time;omega
  simp only [y,Y,date,alarmTime,Bank.rest,Bank.time,Bool.not_eq_true']
  exact and_congr_left' (by omega)

def encoder (f : List Bool → Job) :=
  Rewrite.Report.encoder (fun w => (f w).program) (fun _ => 0)

theorem physical (f : List Bool → Job) (w : List Bool) : (encoder f).row w=(f w).row :=
  Rewrite.Report.physical _ _ w

end Job
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
