import Rule30.DrumPitchPortScript

/-! A single earlier lamp intervention reverses the stored branch before
the two controls act. They may erase, preserve or invert the change. -/
namespace Rule30.DrumPitch.Port
open DrumMirror.Rail (Held copies)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def stay := waitTail++cmd 4

theorem turn (b : Bool) :
    Path stay (List.replicate 5 false) (source 5 b) (source 5 b) :=
  (waitEnd b).concat (single 4 (by decide) b)

theorem turns (n : Nat) (b : Bool) :
    Path (copies stay n) (List.replicate (5*n) false) (source 5 b) (source 5 b) := by
  induction n with
  | zero =>
    intro x ys h
    exact ⟨trivial,h⟩
  | succ n ih =>
    rw [copies,show 5*(n+1)=5*n+5 by omega]
    exact (turn b).concat ih

theorem rotate (n : Nat) : copies wait n++cmd 4=cmd 4++copies stay n := by
  induction n with
  | zero => rw [copies,copies,List.nil_append,List.append_nil]
  | succ n ih =>
    rw [copies,copies,List.append_assoc,ih,wait,stay]
    simp only [List.append_assoc]

theorem splitLead (k d : Nat) :
    lead (k+d)=(beginCode++copies wait k)++(cmd 4++copies stay d) := by
  rw [lead,DrumMirror.Rail.splitCopies,List.append_assoc,List.append_assoc,rotate]
  simp only [List.append_assoc]

variable {x : Row} {ys : List Nat} {n k : Nat} {w u v b : Bool}

theorem exchange (h : Held x (program n w u v++ys) 12 (source 0 b)) (l : k≤n) :
    Held (advance (reverse (advance x (issueAt k))) (5*(n-k)))
      (gate u v++(exitCode w++ys)) 12 (source 5 (!b)) := by
  rw [program,show lead n=lead (k+(n-k)) by rw [Nat.add_sub_of_le l],splitLead,
    List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc] at h
  have z := (capture k b h).2
  rw [size,show 5*k+4=issueAt k by unfold issueAt;omega] at z
  have d := (turns (n-k) (!b) (swap z)).2
  rw [List.length_replicate] at d
  exact d

theorem reversed (h : Held x (program n w u v++ys) 12 (source 0 b)) (l : k≤n) :
    Held (advance (reverse (advance x (issueAt k))) (5*(n-k)+5))
      ys 12 (source 0 (result w u v (!b))) := by
  have z := finish (step (exchange h l))
  rw [add,show 5=1+4 by rfl,add]
  exact z

theorem sensitive (h : Held x (program n w u v++ys) 12 (source 0 b)) (l : k≤n) :
    let y := advance (reverse (advance x (issueAt k))) (5*(n-k)+5)
    tap y≠tap (advance x (period (n+1))) ↔ u=true ∧ v=true := by
  dsimp only
  rw [(given (reversed h l)).1,(given (next h)).1]
  exact (show ∀ w u v b, result w u v (!b)≠result w u v b ↔ u=true ∧ v=true by decide) w u v b

end Rule30.DrumPitch.Port
