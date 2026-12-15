import Rule30.DoubleTapePentDebit
import Rule30.DoubleTapePentRewriteReport

/-!
Serial carry across independently spaced commands. Each block
consumes the literal updated by the preceding block's borrow.
A leading true command exchanges hold and debit for the entire word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Bank
open Two.Feedback
open Five.PairLatch (terminal exact_borrow)
open Five.Tandem (subtract)
open Rewrite (Pass Signal active)
set_option Elab.async false

def bits : List Chunk → List Bool
  | [] => []
  | u::w => u.bits++bits w

def time : List Chunk → Nat
  | [] => 0
  | u::w => u.time+time w

def program : Bool → List Chunk → List Pass
  | _,[] => []
  | d,u::w => u.op d::program false w

def load : Bool → List Chunk → Row → Row
  | _,[],y => y
  | d,u::w,y => (u.op d).make (load false w y)

def read (f : Chunk → Row → List Bool) (x : Row) : List Chunk → List Bool
  | [] => []
  | u::w => f u (run x u.delay)++read f (run x u.time) w

abbrev source := read Chunk.source
abbrev result := read Chunk.result
def borrow (w : List Chunk) (d q : Bool) := terminal (bits w) (enable d q)
def resume (w : List Chunk) (d : Bool) := if w.isEmpty then d else false

variable {u : Chunk} {w v : List Chunk} {x y z : Row} {d q : Bool}

theorem bits_append (w v : List Chunk) : bits (w++v)=bits w++bits v := by
  induction w with
  | nil => rfl
  | cons u w ih => rw [List.cons_append,bits,bits,ih,List.append_assoc]

theorem time_append (w v : List Chunk) : time (w++v)=time w+time v := by
  induction w with
  | nil => rw [List.nil_append,time,Nat.zero_add]
  | cons u w ih => rw [List.cons_append,time,time,ih,Nat.add_assoc]

theorem split (w v : List Chunk) (d : Bool) (y : Row) :
    load d (w++v) y=load d w (load (resume w d) v y) := by
  induction w generalizing d with
  | nil => rfl
  | cons u w ih =>
    rw [List.cons_append,load,load,ih]
    simp [resume]

theorem duration (w : List Chunk) (d : Bool) :
    Rewrite.Report.duration (program d w)=time w := by
  induction w generalizing d with
  | nil => rfl
  | cons u w ih => rw [program,Rewrite.Report.duration,Chunk.period,ih,time]

theorem path (w : List Chunk) (d : Bool) (ps : List Pass) :
    Rewrite.Report.path (program d w++ps)=load d w (Rewrite.Report.path ps) := by
  induction w generalizing d with
  | nil => rfl
  | cons u w ih => rw [program,List.cons_append,Rewrite.Report.path,ih,load]

theorem test (w : List Chunk) (d q : Bool) :
    borrow w d q=true ↔ enable d q=true ∧ value (bits w)=0 := by
  rw [borrow,exact_borrow]
  simp [value]

theorem carry (h : Down x (load d w y)) (s : Signal x q)
    (e : w=[] → d=false) :
    source x w=bits w ∧ result x w=subtract (bits w) (enable d q) ∧
      Down (run x (time w)) y ∧ Signal (run x (time w)) (!(borrow w d q)) := by
  induction w generalizing d x q with
  | nil =>
    rw [e rfl,borrow,bits,terminal,enable]
    simp only [Bool.false_xor,Bool.not_not]
    exact ⟨rfl,rfl,h,s⟩
  | cons u w ih =>
    obtain ⟨a,b⟩ := Chunk.send (u:=u) (d:=d) h s
    have j := Chunk.natural (u:=u) (d:=d) h s
    obtain ⟨c,f,g,r⟩ := ih (d:=false) a b (fun _ => rfl)
    have eq : enable false (u.charge (enable d q))=terminal u.bits (enable d q) := by
      simp [enable,Chunk.charge]
    rw [borrow,eq] at r
    rw [eq] at f
    rw [borrow,bits,time,run_add,Five.Tandem.subtract_append,Five.Tandem.terminal_append]
    refine ⟨?_,?_,g,r⟩
    · rw [source,read,j.data,show read Chunk.source _ w=bits w from c]
    · rw [result,read,j.debit,show read Chunk.result _ w=_ from f]

theorem contact (h : Down x (load d (w++u::v) y)) (s : Signal x q) :
    u.Trace (run x (time w+u.delay)) (load false v y) (borrow w d q) := by
  rw [split,run_add] at *
  cases w with
  | nil => exact Chunk.natural (u:=u) (d:=d) h s
  | cons r w =>
    obtain ⟨_,_,a,b⟩ := carry h s (by simp)
    have t := Chunk.natural (u:=u) (d:=false) a b
    simp only [enable,Bool.false_xor,Bool.not_not] at t
    exact t

theorem wire (h : Down x (load d (w++u::v) y)) (s : Signal x q) :
    run x (time w+u.delay) u.site=false ↔ enable d q=true ∧ value (bits w)=0 := by
  rw [(contact h s).bit,←test];simp

theorem tally (h : Down x (load d w y)) (s : Signal x q) (e : w≠[]) :
    value (result x w)+(enable d q).toNat=
      value (bits w)+2^(bits w).length*(borrow w d q).toNat := by
  rw [(carry h s (fun E => (e E).elim)).2.1]
  exact Five.Tandem.balance _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Bank
