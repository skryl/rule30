import Rule30.DrumPitchTrace

/-! Assemble a slot of 5(n+1) blocks. Its final block both restores the
phase-zero packet and sets up the next input pin. All preceding blocks
honor Tern. Take n = 4R-1 for Pitch. -/
namespace Rule30.DrumPitch
open DrumMirror.Rail (Held copies)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def rearm (v : Bool) := if v then cmd 7 else cmd 6
def period (n : Nat) := 5*n+5
def pins (n : Nat) (b : Bool) := b::List.replicate (5*n+3) false
def codeTail (n : Nat) (v : Bool) := copies wait n++rearm v
def schedule (n : Nat) (v : Bool) := beginCode++codeTail n v
def issueAt (k : Nat) := 4+5*k

variable {x : Row} {ys : List Nat} {v b : Bool} {n k : Nat}

theorem close (h : Held x (rearm v++ys) 12 (source 4 b)) :
    Held (jump x) ys 12 (source 0 (xor b v)) := by
  cases v
  · have u := pass (g:=6) (b:=b) h
    rw [show dest 6 b=source 0 (xor b false) by cases b <;> rfl] at u
    exact u
  · have u := pass (g:=7) (b:=b) h
    rw [show dest 7 b=source 0 (xor b true) by cases b <;> rfl] at u
    exact u

theorem grow (n : Nat) (v : Bool) : codeTail (n+1) v=wait++codeTail n v := by
  rw [codeTail,copies,List.append_assoc,codeTail]

theorem total (n : Nat) (v : Bool) : (schedule n v).length=3*period n := by
  have h : (codeTail n v).length=15*n+3 := by
    induction n with
    | zero => cases v <;> rfl
    | succ n ih =>
      rw [grow,List.length_append,ih,show wait.length=15 by rfl]
      omega
  rw [schedule,List.length_append,h,show beginCode.length=12 by rfl]
  unfold period
  omega

theorem size (n : Nat) (b : Bool) : (pins n b).length=5*n+4 := by
  simp [pins]

theorem delay (n : Nat) (b : Bool) :
    Path (copies wait n) (List.replicate (5*n) false) (source 4 b) (source 4 b) := by
  induction n with
  | zero =>
    intro x ys h
    exact ⟨trivial,h⟩
  | succ n ih =>
    rw [copies,show 5*(n+1)=5*n+5 by omega]
    exact (waitBlock b).concat ih

theorem capture (n : Nat) (b : Bool) :
    Path (beginCode++copies wait n) (pins n b) (source 0 b) (source 4 b) :=
  (startPath b).concat (delay n b)

theorem travel (h : Held x (schedule n v++ys) 12 (source 0 b)) :
    Trace x (pins n b) ∧ Held (advance x (period n)) ys 12 (source 0 (xor b v)) := by
  rw [schedule,codeTail,←List.append_assoc beginCode,List.append_assoc] at h
  obtain ⟨t,a⟩ := capture n b h
  rw [size] at a
  rw [show period n=(5*n+4)+1 by unfold period;omega,add]
  exact ⟨t,close a⟩

theorem before (h : Held x (schedule n v++ys) 12 (source 0 b)) (l : k<n) :
    Held (advance x (issueAt k)) (cmd 4++(waitTail++(codeTail (n-k-1) v++ys))) 12 (source 4 b) := by
  rw [schedule,List.append_assoc] at h
  have first := (startPath b h).2
  rw [show [b,false,false,false].length=4 by rfl] at first
  have reach : ∀ {n : Nat} {x : Row}, k<n → Held x (codeTail n v++ys) 12 (source 4 b) →
      Held (advance x (5*k)) (cmd 4++(waitTail++(codeTail (n-k-1) v++ys))) 12 (source 4 b) := by
    clear l first h
    induction k with
    | zero =>
      intro n x l u
      cases n with
      | zero => omega
      | succ n =>
        rw [grow,wait,List.append_assoc,List.append_assoc] at u
        exact u
    | succ k ih =>
      intro n x l u
      cases n with
      | zero => omega
      | succ n =>
        rw [grow,List.append_assoc] at u
        have g := (waitBlock b u).2
        rw [show (List.replicate 5 false).length=5 by rfl] at g
        rw [show 5*(k+1)=5+5*k by omega,add,Nat.succ_sub_succ_eq_sub]
        exact ih (by omega) g
  rw [issueAt,add]
  exact reach l first

theorem altered
    (h : Held x (cmd 4++(waitTail++(codeTail n v++ys))) 12 (source 4 b)) :
    Held (advance (reverse x) (5*n+5)) ys 12 (source 0 (xor (!b) v)) := by
  have r := (waitEnd (!b) (swap h)).2
  rw [show [false,false,false,false].length=4 by rfl,codeTail,List.append_assoc] at r
  have t := (delay n (!b) r).2
  rw [List.length_replicate] at t
  rw [show 5*n+5=4+5*n+1 by omega,add,add]
  exact close t

end Rule30.DrumPitch
