import Rule30.CouplerStripeSpliceLoad

/-! An explicit common prefix ends just before the result cell.
The remaining word can be the entire uncontrolled physical suffix. -/
namespace Rule30.WriteChain.Splice
open Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Launch (copies block0 west0)

def guard : Word :=
  [false,false,true,false,true,false,true,true,false,true,false,false,false]
def header (m : Nat) := west0 (copies block0 (2*m) guard)
def pin (m : Nat) := (header m).length+1

theorem position (m : Nat) : pin m=24+12*m := by
  have g (n : Nat) : (copies block0 n guard).length=6*n+13 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [copies,block0,List.length_cons,ih];omega
  simp only [pin,header,west0,List.length_cons,g]
  omega

theorem split (m : Nat) (b : Bool) (v : Word) :
    arm m b v=header m ++ (b::(v++[true])) := by
  have g (n : Nat) :
      copies block0 n (tip b v)=copies block0 n guard ++ (b::(v++[true])) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies,ih,copies];rfl
  rw [arm,header,g]
  rfl

theorem size (m : Nat) (b : Bool) (v : Word) :
    (arm m b v).length=pin m+v.length+1 := by
  rw [split]
  simp [pin]
  omega

theorem before (w a b : Word) {j : Nat} (l : j<w.length) :
    atBit (w++a) j=atBit (w++b) j := by
  induction w generalizing j with
  | nil => simp at l
  | cons c w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (by simpa using l)

theorem after (w a : Word) (j : Nat) :
    atBit (w++a) (w.length+j)=atBit a j := by
  induction w with
  | nil => simp
  | cons c w ih => rw [List.length_cons,Nat.succ_add];exact ih

theorem stamp (m : Nat) (b : Bool) (v : Word) :
    place (arm m b v) 4=5 := by
  have g : (reply b v).length=9+v.length := by
    simp only [reply,List.length_drop,four,tip,
      rawSize,List.length_cons,List.length_append,List.length_nil]
    omega
  have h := width (arm m b v) 4
  rw [start,stockLength,size,position,g] at h
  unfold steps at h
  omega

end Rule30.WriteChain.Splice
