import Rule30.DrumPitchSocketGroup

/-! Operate any number of live or quiet groups under a common western command strip. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

variable {x : Row} {ys : List Nat} {u : Data} {g : Kind} {a r : Bool} {n k : Nat}

theorem Panel.pins (h : Panel x ys g u) (i : Nat) (l : i<5) :
    Tern.pin x i=(decide (i=0) && activeGroup g && front u) := by
  have b := dark h.two (by decide) (by decide)
  have c := dark h.three (by decide) (by decide)
  have d := dark h.four (by decide) (by decide)
  rw [aligned] at b c d
  have e := aligned x 0
  rw [stepBy_zero] at e
  have f := dark h.one (by decide) (by decide)
  rw [e] at f
  unfold Tern.pin
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with h0|h0|h0|h0|h0 <;> subst i
  · rw [zero,h.pin];simp
  · exact f
  · exact b
  · exact c
  exact d

theorem Panel.lamps (h : Panel x ys g u) :
    Tern.lamp x 2=false ∧ Tern.lamp x 4=(lit g && front u) := by
  have b := (contacts (extract h.two (by decide))).2.trans
    ((rows g u ⟨2,by decide⟩).2.2.2.1 rfl)
  have d := (contacts (extract h.four (by decide))).2.trans
    ((rows g u ⟨4,by decide⟩).2.2.2.2 rfl)
  rw [aligned,atLamp] at b d
  exact ⟨b,d⟩

def train (a : Bool) (n : Nat) := copies (cmd (middle a)) n
def after (a r : Bool) (n : Nat) := train a n++cmd (close a r)
def script (a r : Bool) (n : Nat) := cmd (start a)++after a r n
def style (a r : Bool) (n k : Nat) : Kind :=
  if k=0 then start a else if k≤n then middle a else close a r

def Loaded (x : Row) (ys : List Nat) (a r : Bool) (n : Nat) (u : Data) :=
  if a then Door x (rest 0++(after a r n++ys)) u
  else Panel x (after a r n++ys) (start a) u

theorem enter (h : Held x (script a r n++ys) 20 (entry u)) :
    Loaded (film x) ys a r n u ∧ (a=true → film x 4=status u) := by
  rw [script,List.append_assoc] at h
  cases a with
  | true => exact ⟨(door h).1,fun _ => (door h).2⟩
  | false =>
    rw [← (formats false r u).1] at h
    exact ⟨panel h,by simp⟩

theorem Loaded.panel (h : Loaded x ys a r n u) : Panel x (after a r n++ys) (start a) u := by
  cases a with
  | true => exact Door.panel h
  | false => exact h

theorem Loaded.open (h : Loaded x ys a r n u) (e : a=true) :
    Door x (rest 0++(after true r n++ys)) u := by subst a;exact h

theorem Loaded.write (h : Loaded x ys a r n u) (e : a=true) (v : Data) :
    Loaded (patch x v) ys a r n v := by subst a;exact (h.open rfl).write v

theorem trainLength (a : Bool) (n : Nat) : (train a n).length=15*n := by
  unfold train
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,sizeCmd,ih];omega

theorem total (a r : Bool) (n : Nat) : (script a r n).length=3*blocks n := by
  rw [script,after,List.length_append,List.length_append,sizeCmd,trainLength,sizeCmd,blocks];omega

theorem unfoldTrain (a : Bool) (n : Nat) : train a (n+1)=cmd (middle a)++train a n := rfl

theorem trainSplit (a : Bool) (k d : Nat) : train a (k+d)=train a k++train a d :=
  DrumMirror.Rail.splitCopies _ _ _

theorem repeatGroups (h : Held x (train a n++ys) 20 (core a u)) :
    Held (stepBy x (5*n)) ys 20 (core a u) := by
  induction n generalizing x with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih =>
    rw [unfoldTrain,List.append_assoc,← (formats a false u).2.2.1] at h
    have t := advance h
    rw [(formats a false u).2.2.2.1] at t
    rw [show 5*(n+1)=5+5*n by omega,stepBy_add]
    exact ih t

theorem finish (h : Held x (after a r n++ys) 20 (core a u)) :
    Held (stepBy x (5*n+5)) ys 20 (entry (turn r u)) := by
  rw [after,List.append_assoc] at h
  have z := repeatGroups h
  rw [← (formats a r u).2.2.2.2.1] at z
  rw [stepBy_add,← (formats a r u).2.2.2.2.2]
  exact advance z

theorem Loaded.afterFirst (h : Loaded x ys a r n u) :
    Held (stepBy (release x) 4) (after a r n++ys) 20 (core a u) := by
  rw [← (formats a r u).2.1]
  exact h.panel.finish

theorem Loaded.next (h : Loaded x ys a r n u) :
    Held (stepBy (release x) (blocks n-1)) ys 20 (entry (turn r u)) := by
  rw [show blocks n-1=4+(5*n+5) by unfold blocks;omega,stepBy_add]
  exact finish h.afterFirst

end Rule30.DrumPitch.Carry.Duplex.Socket
