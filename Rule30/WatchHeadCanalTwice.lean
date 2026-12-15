import Rule30.WatchHeadCanalGeneration

/-! Two full generations. The input scan computes only lengths
and delays. Its bounded inner loops use individual table entries,
without building or dequeuing either generated tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
open Compass.Pulse (Word)
open CTS (Program)
variable (p : Program)

def amount : Nat → Word → Nat
  | _,[] => 0
  | j,a::w => (production p j a).length+amount (j+3) w

def second : Nat → Nat → Nat → Word → Nat
  | _,_,_,[] => 0
  | j,k,d,a::w =>
    let x := production p j a
    span p k d x + second (j+3) (limit k x) (d+3*amount p k x) w

theorem size (j : Nat) (w : Word) : amount p j w=(emitted p j w).length := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih => rw [amount,emitted,List.length_append,ih]

theorem split (j d : Nat) (w v : Word) :
    span p j d (w++v)=span p j d w+span p (limit j w) (d+3*amount p j w) v := by
  induction w generalizing j d with
  | nil => simp [span,limit,amount]
  | cons a w ih =>
    rw [List.cons_append,span,span,ih,endAddress,amount,←Nat.add_assoc]
    congr 2
    omega

theorem composed (j k d : Nat) (w : Word) :
    second p j k d w=span p k d (emitted p j w) := by
  induction w generalizing j k d with
  | nil => rfl
  | cons a w ih => rw [second,emitted,split,ih]

def count (w : Word) := w.length+amount p 0 w
def ticks (w : Word) := duration p w+second p 0 (3*w.length) (3*count p w) w
def outcome (w : Word) := iterateSource CTS.next (CTS.initial p w) (count p w)

theorem add (s : CTS.Config p) (a b : Nat) :
    iterateSource CTS.next s (a+b)=iterateSource CTS.next (iterateSource CTS.next s a) b := by
  induction a generalizing s with
  | zero => simp [iterateSource]
  | succ a ih => rw [Nat.succ_add,iterateSource];exact ih (CTS.next s)

theorem final (w : Word) : outcome p w=state p (3*count p w) (emitted p (3*w.length) (emitted p 0 w)) := by
  have a : 3*count p w=limit (3*w.length) (emitted p 0 w) := by rw [count,size,limit];omega
  rw [outcome,a,count,add]
  change iterateSource CTS.next (result p w) _=_
  rw [finish,size]
  simpa only [List.append_nil,List.nil_append] using reached p (3*w.length) (emitted p 0 w) []

theorem doubleTime (w : Word) :
    launch 0 w+ticks p w=launch (3*count p w) (outcome p w).tape := by
  have a : 3*count p w=limit (3*w.length) (emitted p 0 w) := by rw [count,size,limit];omega
  rw [ticks,←Nat.add_assoc,timing,finish,final,composed,a]
  simpa only [List.append_nil,List.nil_append] using runLength p (3*w.length) (emitted p 0 w) []

theorem concat {c : Fast.Clock} {u v t a b : Nat} (h : Path p c u a v) (q : Path p c v b t) :
    Path p c u (a+b) t := by
  induction h with
  | ready => simpa using q
  | step f _ ih => rw [Nat.succ_add];exact .step f (ih q)

theorem doublePath {c : Fast.Clock} {w : Word} (g : c.Enabled p) (h : c.E=launch 0 w) :
    Path p c 0 (count p w) (ticks p w) := by
  have u : Path p c 0 w.length (duration p w) := by
    have q := path g (j:=0) (u:=0) (w:=w) (v:=[]) (by rw [List.append_nil,h,Nat.add_zero])
    simpa only [List.append_nil,show limit 0 w=3*w.length by simp [limit],Nat.zero_add] using q
  have a : 3*count p w=limit (3*w.length) (emitted p 0 w) := by rw [count,size,limit];omega
  rw [count,ticks,composed,a,size]
  apply concat p u
  have q := path g (j:=3*w.length) (u:=duration p w) (w:=emitted p 0 w) (v:=[])
    (by rw [List.append_nil,h,timing,finish];rfl)
  simpa only [List.append_nil] using q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
