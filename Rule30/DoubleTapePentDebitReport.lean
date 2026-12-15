import Rule30.DoubleTapePentDebitBank

/-!
One all-tick alarm can follow an arbitrarily long carry chain. A
rewrite may also be interrupted at the actual command contact and
continued from that row without changing any later tape content.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
open Two.Feedback
open Five.PairLatch (terminal)
open Five.Tandem (subtract)
open Rewrite (Pass Signal active)
set_option Elab.async false

namespace Bank
open Rewrite.Report (path duration fits Ready alarm)

def short (w : List Chunk) := ∀ u∈w, 142≤u.gap ∧ u.time≤9292

variable {u : Chunk} {w v : List Chunk} {x y z : Row} {d q b : Bool}
variable {ps us : List Pass} {s : State} {t : Nat}

theorem fit (h : short w) (d : Bool) : fits (program d w) := by
  induction w generalizing d with
  | nil => exact fun _ e => (List.not_mem_nil e).elim
  | cons u w ih =>
    intro p m
    rw [program,List.mem_cons] at m
    rcases m with e|e
    · rw [e,Chunk.period]
      exact h _ List.mem_cons_self
    exact ih (fun _ r => h _ (List.mem_cons_of_mem _ r)) false p e

theorem joined (a : fits us) (b : fits ps) : fits (us++ps) := by
  intro p m
  rcases List.mem_append.mp m with h|h
  · exact a _ h
  exact b _ h

theorem duration_append (us ps : List Pass) :
    Rewrite.Report.duration (us++ps)=Rewrite.Report.duration us+Rewrite.Report.duration ps := by
  induction us with
  | nil => simp [Rewrite.Report.duration]
  | cons p us ih =>
    rw [List.cons_append,Rewrite.Report.duration,Rewrite.Report.duration,ih,Nat.add_assoc]

theorem active_result (w : List Chunk) (d : Bool) (s : State) (e : w=[] → d=false) :
    active (Rewrite.Report.result (program d w) s)=(!(borrow w d (active s))) := by
  induction w generalizing d s with
  | nil =>
    rw [e rfl,borrow,bits,terminal,enable]
    simp only [Bool.false_xor,Bool.not_not]
    rfl
  | cons u w ih =>
    rw [program]
    change active (Rewrite.Report.result (program false w) ((u.op d).next (active s)))=_
    rw [ih _ _ (fun _ => rfl),Chunk.active_next,borrow,borrow,bits,Five.Tandem.terminal_append]
    simp [enable,Chunk.charge]

theorem criterion (w : List Chunk) (d : Bool) (s : State) (e : w≠[]) :
    Rewrite.Report.result (program d w) s=0 ↔
      enable d (active s)=true ∧ value (bits w)=0 := by
  have r (k : State) : k=0 ↔ active k=false := by simp [active]
  rw [r,active_result w d s (fun h => (e h).elim),←test]
  simp [active]

theorem continue_at (ok : fits ps)
    (h : Ready ps (run x t) s) (le : t≤9292) (i : Nat) :
    alarm.fires (run x i) ↔
      i=t+Rewrite.Report.duration ps+6566 ∧ Rewrite.Report.result ps s=0 := by
  by_cases p : t≤i
  · have a := h.report ok (i-t)
    rw [←run_add,Nat.add_sub_of_le p] at a
    exact a.trans (and_congr_left' (by omega))
  have a := h.1
  rw [show t=i+(t-i) by omega,run_add] at a
  exact iff_of_false (Rewrite.Report.away a ok (by omega)) (by omega)

def rest (u : Chunk) (w : List Chunk) := u.time-u.delay+time w
def tail (u : Chunk) (z : Row) := run z (u.time-u.delay)
def raw (u : Chunk) (w : List Chunk) (z : Row) := u.source z++source (tail u z) w
def updated (u : Chunk) (w : List Chunk) (z : Row) := u.result z++result (tail u z) w

theorem resumed (a : u.Trace z (load false w y) b) :
    raw u w z=bits (u::w) ∧ updated u w z=subtract (bits (u::w)) b ∧
      Down (run z (rest u w)) y ∧
      Signal (run z (rest u w)) (!(terminal (bits (u::w)) b)) := by
  obtain ⟨r,g,h,m⟩ := carry (d:=false) (w:=w) a.lower (Chunk.Signal_at a) (fun _ => rfl)
  have e : enable false (u.charge b)=terminal u.bits b := by simp [enable,Chunk.charge]
  rw [borrow,e] at m
  rw [e] at g
  rw [raw,updated,tail,a.data,a.debit,r,g,bits,Five.Tandem.subtract_append,
    Five.Tandem.terminal_append,rest,run_add]
  exact ⟨rfl,rfl,h,m⟩

theorem exact (a : u.Trace z (load false w (Rewrite.Report.path [])) b)
    (h : short (u::w)) (i : Nat) :
    alarm.fires (run z i) ↔ i=rest u w+6566 ∧ b=true ∧ value (bits (u::w))=0 := by
  have l := a.lower
  rw [←path,List.append_nil] at l
  have k : short w := fun _ p => h _ (List.mem_cons_of_mem _ p)
  have le := (h u List.mem_cons_self).2
  have c := continue_at (fit k false) ⟨l,a.phase⟩ (by omega) i
  rw [c,duration,rest]
  apply and_congr_right'
  have e := active_result w false (Rewrite.phase (u.charge b)) (fun _ => rfl)
  rw [Rewrite.active_phase,borrow,
    show enable false (u.charge b)=terminal u.bits b by simp [enable,Chunk.charge],
    ←Five.Tandem.terminal_append,Five.PairLatch.exact_borrow] at e
  rw [bits]
  have r (s : State) : s=0 ↔ active s=false := by simp [active]
  rw [r,e]
  simp [value]

end Bank
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
