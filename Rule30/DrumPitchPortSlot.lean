import Rule30.DrumPitchPortShield

/-! Use the last L block in each slot as a two-cell write port.
The complete Pitch front precedes that block. -/
namespace Rule30.DrumPitch.Port
open DrumMirror.Rail (Held copies)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def lead (n : Nat) := (beginCode++copies wait n)++cmd 4
def exitCode (w : Bool) := body++rearm w
def program (n : Nat) (w u v : Bool) := lead n++(gate u v++exitCode w)
def result (w u v b : Bool) := xor (applyBit u v b) w

variable {x : Row} {ys : List Nat} {n : Nat} {w u v b : Bool}

theorem old (n : Nat) (w : Bool) : schedule (n+1) w=program n w true true := by
  rw [schedule,codeTail,show copies wait (n+1)=copies wait n++wait by
    rw [DrumMirror.Rail.splitCopies];rfl]
  simp only [wait,waitTail,program,lead,exitCode,List.append_assoc]
  rfl

theorem approach (n : Nat) (b : Bool) :
    Path (lead n) (pins n b++[false]) (source 0 b) (source 5 b) :=
  (capture n b).concat (single 4 (by decide) b)

theorem openPort (h : Held x (program n w u v++ys) 12 (source 0 b)) :
    Trace x (pins n b++[false]) ∧
    Held (advance x (period n)) (gate u v++(exitCode w++ys)) 12 (source 5 b) := by
  rw [program,List.append_assoc,List.append_assoc] at h
  have d := approach n b h
  rw [List.length_append,size,show [false].length=1 by rfl] at d
  exact d

theorem finish (h : Held x (exitCode w++ys) 12 (source 1 b)) :
    Held (advance x 4) ys 12 (source 0 (xor b w)) := by
  rw [exitCode,List.append_assoc] at h
  have z := (bodyPath b h).2
  rw [show [false,false,false].length=3 by rfl] at z
  rw [show 4=3+1 by rfl,add]
  exact close z

theorem next (h : Held x (program n w u v++ys) 12 (source 0 b)) :
    Held (advance x (period (n+1))) ys 12 (source 0 (result w u v b)) := by
  rw [show period (n+1)=period n+1+4 by unfold period;omega,add,add]
  exact finish (step (openPort h).2)

theorem change {r s : Bool} (h : Held x (program n w r s++ys) 12 (source 0 b)) (u v : Bool) :
    Held (advance (put (advance x (period n)) u v) 5) ys 12 (source 0 (result w u v b)) := by
  have r := finish (inject (openPort h).2 u v)
  rw [show 5=1+4 by rfl,add]
  exact r

theorem quietSlot (h : Live (n+1) w x b) (u v : Bool) :
    Live (n+1) w (advance (put (advance x (period n)) u v) 5) (result w u v b) := by
  intro m
  have z : Held x (schedule (n+1) w++copies (schedule (n+1) w) m) 12 (source 0 b) := h (m+1)
  rw [old n w] at z
  rw [old n w]
  exact change z u v

end Rule30.DrumPitch.Port
