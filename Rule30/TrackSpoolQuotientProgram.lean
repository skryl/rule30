import Rule30.TrackSpoolQuotientSlots
import Rule30.TrackSpoolQuotientCount

/-!
The list of plates is compiled only from constant order parameters and
the input markers, with no input-dependent control decisions. The trace
relation tracks every output slot before its physical realization.
-/
namespace Rule30.TrackSpool.Quotient
open LampStop.Octave (Op execute execute_append)

inductive Trace : S → List Op → S → Tape → Prop where
  | nil (q : S) : Trace q [] q []
  | cons {q q' : S} {v : List Op} {w : Tape} (k : S) (b last : Bool)
      (h : Trace (if last then count k.val b q else q) v q' w) :
      Trace q (slot k b last ++ v) q' ((b && decide (q=k))::w)

variable {q q' : S} {v : List Op} {w : Tape}

theorem Trace.measure (h : Trace q v q' w) : v.length=18*w.length ∧ execute v q=q' := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons k b l h ih =>
    rw [List.length_append,size_slot,List.length_cons,execute_append,slot_ok]
    exact ⟨by omega,ih.2⟩

def header (d : S) (w : Tape) := w.flatMap (advance d) ++ dispatch

theorem header_size (d : S) (w : Tape) : (header d w).length=8*w.length+23 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [header,List.flatMap_cons,List.append_assoc,List.length_append,size_advance,
      List.length_cons]
    unfold header at ih
    omega

theorem header_read (d : S) (q : S) (w : Tape) :
    execute (header d w) q=collapse (scan d.val q w) := by
  induction w generalizing q with
  | nil => exact dispatch_ok q
  | cons b w ih =>
    rw [header,List.flatMap_cons,List.append_assoc,execute_append,advance_ok,scan]
    exact ih _

def report (d : S) (b : Bool) : Nat → List Op
  | 0 => slot d b true
  | a+1 => slot d b false ++ report d b a

def token (d : S) (a : Nat) (b : Bool) := slot 7 b false ++ report d b a
def body (d : S) (a : Nat) (w : Tape) := w.flatMap (token d a)
def script (d : S) (a : Nat) (w : Tape) := header d w ++ body d a w

theorem report_read (d : S) (b : Bool) (a : Nat)
    (h : Trace (count d.val b q) v q' w) :
    Trace q (report d b a ++ v) q'
      (List.replicate (a+1) (b && decide (q.val=d.val)) ++ w) := by
  simp only [←Fin.ext_iff]
  induction a with
  | zero => exact Trace.cons d b true h
  | succ a ih =>
    rw [report,List.append_assoc,List.replicate_succ,List.cons_append]
    exact Trace.cons d b false ih

theorem body_read (d : S) (a : Nat) (q : S) (w : Tape) :
    Trace q (body d a w) (scan d.val q w) (image d.val a q w) := by
  induction w generalizing q with
  | nil => exact Trace.nil q
  | cons b w ih =>
    rw [body,List.flatMap_cons,token,List.append_assoc,scan,image,block,List.cons_append]
    exact Trace.cons 7 b false (report_read d b a (ih (count d.val b q)))

theorem layout (d : S) (a : Nat) (w : Tape) :
    (script d a w).length=8*w.length+23+18*((a+2)*w.length) := by
  rw [script,List.length_append,header_size,(body_read d a 0 w).measure.1,size]

theorem terminal (d : S) (a : Nat) (w : Tape) :
    execute (script d a w) 0=finished d.val w := by
  rw [script,execute_append,header_read]
  exact (body_read d a (branch d.val w) w).measure.2

end Rule30.TrackSpool.Quotient
