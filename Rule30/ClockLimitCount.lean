import Rule30.ClockLimitScore

/-!
Encode one Boolean letter as one fixed block. Six turns preserve
the bit under test and return the idle phase to 17, so subsequent
letters use exactly the same encoding. The initial bit is true.
The score is the ordinary count of ones in the unexpanded input.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open Weave (Script Block width offset base score state duration)
open ForwardLoom.Weave.Block

def text : List Bool → Script
  | [] => []
  | b::w => some b :: none :: none :: none :: none :: none :: none :: text w

def piece (b : Bool) : List Block :=
  (List.replicate 36 (Weave.triple b)).flatten ++ List.replicate 6 turn

def ticks (m k : Nat) := 1697+112608*m+1224*k
def copies (m k : Nat) := (ticks m k+17)/306+1
def stop (m k : Nat) := date (ticks m k) (copies m k)
def inlet (m k : Nat) : Int := 147312*↑m+1293+1401*↑(copies m k)
def layout (m k : Nat) := 17+3468*m+22+27*copies m k

def test (w : List Bool) (k : Nat) := seed (text w) k true

theorem size (b : Bool) : width (piece b)=147312 ∧ offset (piece b)=3468 := by
  cases b <;> decide +kernel

theorem script_score (w : List Bool) : score (text w) true=w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [text,Weave.score,Weave.update,Weave.points,ih,List.count_cons,Nat.add_comm]

theorem report (w : List Bool) (k : Nat) :
    Rings (test w k) ↔ w.count true≤k := by rw [test,comparison,script_score]

theorem concat (w : List Bool) (b : Bool) : program (text (b::w))=piece b++program (text w) := by
  have f (u : Script) (n : Nat) :
      Weave.program (List.replicate n (some b)++u)=
        (List.replicate n (Weave.triple b)).flatten ++ Weave.program u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,List.replicate_succ,List.flatten_cons,List.append_assoc]
      change Weave.triple b ++ Weave.program _=_
      rw [ih]
  rw [text,program,Weave.closed,expand,f,piece,List.append_assoc,List.append_assoc]
  rfl

theorem properties (w : List Bool) :
    width (program (text w))=147312*w.length+1293 ∧
    offset (program (text w))=3468*w.length+22 ∧
    base (expand (text w))=112608*w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [concat,Weave.width_add,Weave.offset_add,(size b).1,(size b).2,List.length_cons]
    have t (u : Script) (n : Nat) :
        base (List.replicate n (some b)++u)=2969*n+base u := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ,List.cons_append,Weave.base,ih,Weave.clock];omega
    rw [text,expand,t]
    change _ ∧ _ ∧ 2969*36+(954+(954+(954+(954+(954+(954+base (expand (text w))))))))=_
    omega

theorem shapes (w : List Bool) (k : Nat) :
    target (text w) k=ticks w.length k ∧ length (text w) k=copies w.length k ∧
    finish (text w) k=stop w.length k ∧ origin (text w) k=inlet w.length k ∧
    port (program (text w)) (length (text w) k)=layout w.length k := by
  obtain ⟨x,y,z⟩ := properties w
  have t : target (text w) k=ticks w.length k := by rw [target,z];rfl
  have l : length (text w) k=copies w.length k := by rw [length,t];rfl
  refine ⟨t,l,?_,?_,?_⟩
  · rw [finish,t,l];rfl
  · rw [origin,start,x,l,inlet];omega
  · rw [port,Weave.offset_add,l,y,(counts _).2.1,layout];omega

end Rule30.ClockLimit
