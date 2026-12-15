import Rule30.DoubleTapeRemotePath
import Rule30.DoubleTapePentDebitCausal

/-! The 64-site alarm handles unbounded-width X and Y banks and any
distances. X is debited first. Its result rewrites the physical
command which decides whether to debit Y. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler
set_option Elab.async false


open Pent.Debit (Job Chunk)
open Pent.Rewrite (Pass Signal)
open Pent.Rewrite.Report renaming duration → ticks
open Two.Feedback Five.Tandem

def lab (ps : List Pass) (x : Row) := shift x (2-site (index (ticks ps)))

theorem local_row (ps : List Pass) (q : Pent.State) :
    lab ps (input ps q)=seed ps q := by
  funext i
  rw [lab,input,start,shift,shift,shift]
  congr 1
  omega

theorem bank (w : List Chunk) (d : Bool) (ps : List Pass) :
    path (Pent.Debit.Bank.program d w++ps)=Pent.Debit.Bank.load d w (path ps) := by
  induction w generalizing d with
  | nil => rfl
  | cons u w ih => rw [Pent.Debit.Bank.program,List.cons_append,path,ih,Pent.Debit.Bank.load]

def row (j : Job) := input j.program 0
def source (j : Job) := lab j.program (row j)
def contact (j : Job) := run (source j) (Pent.Debit.Bank.time j.X)
def written (j : Job) := run (source j) j.date
def changed (j : Job) := (j.head.op j.positive).change (contact j)

theorem live (j : Job) :
    Pent.Debit.Bank.source (source j) j.X=j.x ∧ Pent.Debit.Bank.result (source j) j.X=subtract j.x true ∧
    Pent.Down (contact j) ((j.head.op j.positive).make
      (Pent.Debit.Bank.load false j.tail Five.Velocity.arm)) ∧ Signal (contact j) j.nonzero := by
  have a : Ready j.program (source j) 0 := by rw [source,row,local_row];exact loaded _ _
  have r := a.1
  rw [Job.program,bank,←List.append_nil (Pent.Debit.Bank.program j.positive j.Y),bank] at r
  have t := Pent.Debit.Bank.carry r (Pent.Rewrite.signal a.2) (fun _ => rfl)
  change _ ∧ _ ∧ _ ∧ Signal _ (!(Pent.Debit.Bank.borrow j.X false false)) at t
  rw [j.borrow] at t
  exact t

theorem selects (j : Job) :
    j.head.Trace (written j) (Pent.Debit.Bank.load false j.tail Five.Velocity.arm) j.armed := by
  rw [written,Job.date,run_add]
  exact Chunk.natural (u:=j.head) (d:=j.positive) (live j).2.2.1 (live j).2.2.2

theorem switched (j : Job) :
    j.head.Trace (changed j) (Pent.Debit.Bank.load false j.tail Five.Velocity.arm) (!j.armed) :=
  Chunk.altered (u:=j.head) (d:=j.positive) (live j).2.2.1 (live j).2.2.2

theorem effect (j : Job) :
    written j j.head.site=(!j.armed) ∧ changed j j.head.site=j.armed ∧
    Pent.Debit.Bank.raw j.head j.tail (written j)=j.y ∧ Pent.Debit.Bank.raw j.head j.tail (changed j)=j.y ∧
    Pent.Debit.Bank.updated j.head j.tail (written j)=subtract j.y j.armed ∧
    Pent.Debit.Bank.updated j.head j.tail (changed j)=subtract j.y (!j.armed) := by
  obtain ⟨a,b,_⟩ := Pent.Debit.Bank.resumed (selects j)
  obtain ⟨c,d,_⟩ := Pent.Debit.Bank.resumed (switched j)
  exact ⟨(selects j).bit,by rw [(switched j).bit,Bool.not_not],a,c,b,d⟩

theorem verdict (j : Job) :
    Pent.Rewrite.Report.result j.program 0=0 ↔ j.armed=true ∧ Pent.Debit.value j.y=0 := by
  have a := Pent.Debit.Bank.active_result j.X false 0 (fun _ => rfl)
  change Pent.Rewrite.active _=(!Pent.Debit.Bank.borrow j.X false false) at a
  rw [j.borrow] at a
  rw [Job.program,Pent.Rewrite.Report.result,List.foldl_append]
  exact (Pent.Debit.Bank.criterion j.Y j.positive (Pent.Rewrite.Report.result
    (Pent.Debit.Bank.program false j.X) 0) (by simp [Job.Y])).trans (by rw [a];rfl)

theorem halt (j : Job) (t : Nat) :
    First (row j) t ↔ t=delay j.program ∧ j.armed=true ∧ Pent.Debit.value j.y=0 := by
  rw [row,first,verdict]

theorem iff_halt (j : Job) :
    alarm.eventually (row j) ↔ j.armed=true ∧ Pent.Debit.value j.y=0 := by
  rw [row,detect,verdict]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
