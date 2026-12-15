import Rule30.CompassBellApertureSevenSoundRelayMark
import Rule30.CompassBellApertureSevenSoundRelayLaunch

/-! An arbitrary parity stream after the generated Queue head.
Each literal appears exactly once. Five command times suffice
for another letter and the very last needs just one. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)
open Rule30.Two.Feedback.Five (eval act State)

def block (b : Bool) : Bits := [b,false,false,false,false]
def stream (v : Bits) := v.flatMap block
def body (v : Bits) : Bits := [false,false]++stream v
def script (v : Bits) (c : Bool) : Bits := body v++[c]
def depth (n : Nat) := 2+5*n
def total (n : Nat) := depth n+1
def start (a : Bool) : Rule30.Two.Feedback.Five.State := if a then 0 else 4
def on (a : Bool) (s : Rule30.Two.Feedback.Five.State) :=
  if a then decide (s.val=2 ∨ s.val=3) else false
def parity : Bits → Bool
  | [] => false
  | b::v => b ^^ parity v

theorem entry (b : Bool) : eval [false,false] (initial b)=start b := by cases b <;> rfl

theorem join (u v : Bits) : parity (u++v)=(parity u ^^ parity v) := by
  induction u with
  | nil => simp [parity]
  | cons c u ih => rw [List.cons_append,parity,ih,parity,Bool.xor_assoc]

theorem width (v : Bits) : (stream v).length=5*v.length := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    change (block c++stream v).length=_
    rw [List.length_append,ih,show (block c).length=5 from rfl,List.length_cons];omega

theorem span (v : Bits) : (body v).length=depth v.length := by
  rw [body,List.length_append,width];rfl

theorem size (v : Bits) (c : Bool) : (script v c).length=total v.length := by
  rw [script,List.length_append,span];rfl

def holds (b : Bool) (s : Rule30.Two.Feedback.Five.State) := decide (s=4)==(!b)

private theorem beginAt (b : Bool) : holds b (start b)=true ∧ on b (start b)=false :=
  by decide +revert +kernel

private theorem rotate (b c : Bool) (s : Rule30.Two.Feedback.Five.State) :
    holds b s=true → holds b (eval (block c) s)=true ∧
    on b (eval (block c) s)=(on b s ^^ (b && c)) := by decide +revert +kernel

private theorem finish (b c : Bool) (s : Rule30.Two.Feedback.Five.State) :
    holds b s=true → accept (eval [c] s)=(on b s ^^ (b && c)) := by decide +revert +kernel

private theorem distribute (a b c : Bool) : (a && (b ^^ c))=((a && b) ^^ (a && c)) := by
  cases a <;> simp

theorem scan (b : Bool) (v : Bits) (s : Rule30.Two.Feedback.Five.State) (h : holds b s=true) :
    holds b (eval (stream v) s)=true ∧
    on b (eval (stream v) s)=(on b s ^^ (b && parity v)) := by
  induction v generalizing s with
  | nil => simp [parity,stream,eval,h]
  | cons c v ih =>
    change holds _ (eval (block c++stream v) _)=_ ∧ on _ (eval (block c++stream v) _)=_
    have a := rotate b c s h
    have r := ih _ a.1
    rw [Rule30.Two.Feedback.Five.compose,r.2,a.2,parity,distribute b c,Bool.xor_assoc]
    exact ⟨r.1,rfl⟩

theorem truth (b : Bool) (v : Bits) (c : Bool) :
    accept (eval (script v c) (initial b))=(b && (parity v ^^ c)) := by
  have a := scan b v (start b) (beginAt b).1
  rw [script,body,Rule30.Two.Feedback.Five.compose,Rule30.Two.Feedback.Five.compose,
    entry,finish b c _ a.1,a.2,(beginAt b).2,Bool.false_xor,distribute]

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
