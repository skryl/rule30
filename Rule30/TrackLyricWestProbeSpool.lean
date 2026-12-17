import Rule30.TrackLyricWestProbeEchoCM

/-! A single finite record for a mirror clock. An adjacent-link
update consumes three successive records per neighbor. The launch
bit is considered only at the origin. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1500

structure History (α : Type) where
  now : α
  one : α
  two : α

def shift {α : Type} (a : α) (v : History α) : History α := ⟨a,v.now,v.one⟩
def history {α : Type} (a : α) (g : Nat → α) : Nat → History α
  | 0 => ⟨g 0,a,a⟩
  | t+1 => shift (g (t+1)) (history a g t)
def project {α β : Type} (f : α → β) (s : History α) : History β :=
  ⟨f s.now,f s.one,f s.two⟩

variable {α β : Type}

theorem image (p : α → β) (z : α) (g : Nat → α) (t : Nat) :
    project p (history z g t)=history (p z) (fun i => p (g i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,history,←ih]
    rfl

theorem current (z : α) (g : Nat → α) (t : Nat) : (history z g t).now=g t := by
  cases t <;> rfl

theorem one (z : α) (g : Nat → α) (t : Nat) :
    (history z g t).one=if 1≤t then g (t-1) else z := by
  cases t with
  | zero => rfl
  | succ t => rw [history,shift,current,if_pos (by omega),Nat.add_sub_cancel]

theorem two (z : α) (g : Nat → α) (t : Nat) :
    (history z g t).two=if 2≤t then g (t-2) else z := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [history,shift,one];simp

structure Motor where
  mirror : Bool
  wave : Pair
  color : Color

def idle : Motor := ⟨false,blank,0⟩
def turn (base pulse : Bool) (l c r : History Motor) : Motor :=
  if base then
    let a := c.one.mirror || r.now.wave.2
    ⟨pulse,(a,false),spin c.now.color a⟩
  else
    let m := l.two.mirror
    let a := l.now.wave.1
    ⟨m,(a && !m,r.now.wave.2 || (a && m)),0⟩

def rotor (f : Nat → Bool) (j t : Nat) : Motor :=
  ⟨slowWire f j t,drum f t j,if j=0 then dial f t else 0⟩
def spool (f : Nat → Bool) (j t : Nat) := history idle (rotor f j) t

theorem initial (f : Nat → Bool) (g : f 0=false) (j : Nat) : rotor f j 0=idle := by
  cases j <;> simp [rotor,slowWire,drum,dial,idle,g]

theorem input (f : Nat → Bool) (t : Nat) :
    (spool f 0 t).one.mirror=(decide (0<t) && f (t-1)) := by
  rw [spool,one]
  split
  · rw [decide_eq_true (by omega),Bool.true_and];rfl
  rw [decide_eq_false (by omega)];rfl

theorem mirror (f : Nat → Bool) (t j : Nat) :
    (spool f j t).two.mirror=slowWire f (j+1) (t+1) := by
  rw [spool,two,slowWire]
  split
  · rw [decide_eq_true (by omega),Bool.true_and,show t+1-3=t-2 by omega]
    rfl
  rw [decide_eq_false (by omega)]
  rfl

theorem spoolStep (f : Nat → Bool) (t j : Nat) :
    turn (decide (j=0)) (f (t+1)) (spool f (j-1) t) (spool f j t)
      (spool f (j+1) t)=rotor f j (t+1) := by
  cases j with
  | zero =>
    rw [turn,if_pos (by simp),input]
    simp only [spool,current,rotor,slowWire,drum,dial,if_true]
  | succ j =>
    rw [turn,if_neg (by simp),Nat.add_sub_cancel,mirror]
    simp only [spool,current,rotor,drum,Nat.succ_ne_zero,if_false]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
