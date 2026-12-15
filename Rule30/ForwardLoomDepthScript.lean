import Rule30.ForwardLoomDepthPhase

/-! Single-frame translation. Drop the constant final E, read
only the U positions, then prefix one U. The middle symbol is
invisible to the script. -/
namespace Rule30.SparseTag.Depth
open Duel (tag terms)

def decode (w : Bits) := true::Record.extract (w.length/14-1) w

def isU (x : Token) := decide (x=some true)
def reference (N : Nat) := (N+27)/28-1
def middle (m n : Nat) := reference (size m n)

variable (m n : Nat) (b : Bool)

theorem ceiling : size m n≤size (middle m n) (middle m n) := by
  unfold size middle reference size;omega

theorem center : middle m m=m := by unfold middle reference size;omega

private theorem scan (xs : Line) (w : Bits) :
    Record.extract xs.length (inputs xs++w)=xs.map isU := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a : (frame x).length=14 ∧ decide (frame x=frame (some true))=isU x := by
      cases x with
      | none => decide
      | some c => cases c <;> decide
    rw [show inputs (x::xs)=frame x++inputs xs from rfl,List.append_assoc,List.length_cons,
      Record.extract,←a.1,List.take_left,List.drop_left,ih,a.2,List.map_cons]

theorem decoded : decode (raw m n b)=terms m n := by
  let xs := arm m b++group n
  have a : raw m n b=inputs xs++frame none := by
    simp [raw,line,arm,xs,inputs,tag]
  have d : size m n/14-1=xs.length := by
    simp only [size,xs,arm,List.length_append,List.length_cons,List.length_nil,count]
    omega
  have g : isU (some true)=true := rfl
  have e : isU (tag b)=false := by cases b <;> rfl
  rw [decode,length,a,d,scan]
  simp [xs,arm,group,letters,g,e,terms,body,units,List.replicate_succ]

theorem dimensions : (terms m n).length=size m n/14 := by
  simp only [terms,body,units,size,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem hidden : decode (raw m n true)=decode (raw m n false) := by rw [decoded,decoded]

end Rule30.SparseTag.Depth
