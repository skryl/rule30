import Rule30.DoubleTapePentDebitEdit

/-!
A causal cut at any pair in X=0, even with other blocks of arbitrary
size on both sides. Flipping the final high digit itself switches
every later borrow command through the Y branch. The Y literals and
the stationary alarm deadline are unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
open Two.Feedback
open Five.Fourth.Edit (Index)
open Five.PairLatch (terminal exact_borrow)
open Five.Tandem (subtract)
open Rewrite (Signal active)
set_option Elab.async false

structure Cut (j : Job) where
  left : List Chunk
  gap : Nat
  right : List Chunk
  split : j.X=left++Edit.zero gap::right
  zero : value j.x=0

namespace Cut

variable {j : Job}

def start (c : Cut j) := run j.row (Bank.time c.left)
def date (c : Cut j) (i : Index) := Bank.time c.left+Edit.date c.gap i
def altered (c : Cut j) (i : Index) := Edit.changed c.start c.gap i
def delay (c : Cut j) (i : Index) := (Edit.zero c.gap).time-Edit.date c.gap i
def arrival (c : Cut j) (i : Index) := run (c.altered i) (c.delay i+Bank.time c.right)
def written (c : Cut j) (i : Index) := run (c.arrival i) j.head.delay
def suffix (c : Cut j) := Bank.program false c.right++Bank.program j.positive j.Y

theorem one (c : Cut j) (i : Index) (a : Int) :
    c.altered i a≠run j.row (c.date i) a ↔ a=Edit.site c.gap i := by
  rw [date,run_add]
  exact Edit.one c.start _ _ _

theorem low (c : Cut j) : j.nonzero=false := by simp [Job.nonzero,c.zero]

theorem before (c : Cut j) :
    Down c.start ((Edit.op c.gap).make (Rewrite.Report.path c.suffix)) ∧ Signal c.start false := by
  obtain ⟨a,b⟩ := j.initial
  rw [c.split,Bank.split] at a
  obtain ⟨_,_,v,h⟩ := Bank.carry a b (fun _ => rfl)
  have e := (j.borrow).trans c.low
  rw [Bank.borrow,c.split,Bank.bits_append,Five.Tandem.terminal_append,exact_borrow] at e
  have r : Bank.borrow c.left false false=true := by
    unfold Bank.borrow
    exact (Bool.and_eq_true_iff.mp (by simpa only [Bool.not_eq_false'] using e)).1
  rw [r] at h
  rw [suffix,Bank.path,←List.append_nil (Bank.program j.positive j.Y),Bank.path]
  have t : Bank.resume c.left false=false := by simp [Bank.resume]
  rw [t] at v
  exact ⟨v,h⟩

theorem last (c : Cut j) :
    run j.row (Bank.time c.left+(c.gap+163)) (-69-↑c.gap)=true := by
  rw [run_add]
  exact Edit.last c.before.1 c.before.2

theorem next (c : Cut j) (i : Index) :
    Rewrite.Report.Ready c.suffix (run (c.altered i) (c.delay i)) (Edit.phase i) :=
  Edit.reroute c.before.1 c.before.2 i

theorem returned (c : Cut j) (i : Index) :
    active (Rewrite.Report.result (Bank.program false c.right) (Edit.phase i))=true := by
  rw [Bank.active_result _ _ _ (fun _ => rfl),(Edit.high i).1,Bank.borrow,exact_borrow]
  rfl

theorem arrival_time (c : Cut j) (i : Index) :
    c.date i+(c.delay i+Bank.time c.right)=Bank.time j.X := by
  have h := Edit.bounds c.gap i
  rw [date,delay,c.split,Bank.time_append,Bank.time]
  omega

theorem ready (c : Cut j) (i : Index) :
    Down (c.arrival i) ((j.head.op j.positive).make
      (Bank.load false j.tail (Rewrite.Report.path []))) ∧ Signal (c.arrival i) true := by
  have a := Rewrite.Report.Ready.advance (us:=Bank.program false c.right)
      (ps:=Bank.program j.positive j.Y) (c.next i)
  rw [Bank.duration] at a
  have r := Rewrite.signal a.2
  rw [c.returned] at r
  have v := a.1
  rw [←List.append_nil (Bank.program j.positive j.Y),Bank.path] at v
  rw [arrival,run_add]
  exact ⟨v,r⟩

theorem selects (c : Cut j) (i : Index) :
    j.head.Trace (c.written i) (Bank.load false j.tail (Rewrite.Report.path [])) (!j.armed) := by
  have a := Chunk.natural (u:=j.head) (d:=j.positive) (c.ready i).1 (c.ready i).2
  rw [Job.armed,c.low]
  have e : (!enable j.positive false)=enable j.positive true := by cases j.positive <;> rfl
  rw [e]
  exact a

theorem causal (c : Cut j) (i : Index) :
    c.written i j.head.site=(!j.written j.head.site) ∧
    Bank.raw j.head j.tail (c.written i)=j.y ∧
    Bank.updated j.head j.tail (c.written i)=subtract j.y (!j.armed) := by
  obtain ⟨a,b,_⟩ := Bank.resumed (c.selects i)
  exact ⟨by rw [(c.selects i).bit,j.selects.bit],a,b⟩

theorem pulse (c : Cut j) (i : Index) (h : j.short) (t : Nat) :
    Pent.Report.alarm.fires (run (c.altered i) t) ↔
      c.date i+t=j.alarmTime ∧ j.armed=false ∧ value j.y=0 := by
  have hs := h.1
  rw [c.split] at hs
  have hr : Bank.short c.right := fun _ e =>
    hs _ (List.mem_append_right _ (List.mem_cons_of_mem _ e))
  have le := (hs _ (List.mem_append_right _ List.mem_cons_self)).2
  have f : Rewrite.Report.fits c.suffix :=
    Bank.joined (Bank.fit hr false) (Bank.fit h.2 j.positive)
  have a := Bank.continue_at f (c.next i) (by unfold delay;omega) t
  rw [a,suffix,Bank.duration_append,Bank.duration,Bank.duration]
  apply and_congr
  · have e := c.arrival_time i
    unfold Job.alarmTime
    omega
  unfold Rewrite.Report.result
  rw [List.foldl_append]
  change Rewrite.Report.result (Bank.program j.positive j.Y)
    (Rewrite.Report.result (Bank.program false c.right) (Edit.phase i))=0 ↔ _
  rw [Bank.criterion j.Y _ _ (by simp [Job.Y]),c.returned,Job.armed,c.low]
  apply and_congr_left'
  cases j.positive <;> decide

end Cut
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
