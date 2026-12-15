import Rule30.DoubleTapeProbeMirrorTurn

/-! Increase precision by one bit without changing the logical
value. At the measured zero the next physical tap decides whether
a third pass is needed. The first two passes give time to calibrate
and sample, even when the event is at the end of a cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def want (z : Memory) (k : Nat) := pin z && !(test z k)
def extra (z : Memory) (k : Nat) := (stop z k).cells (tap z k) == want z k

def grow (z : Memory) (k : Nat) :=
  let y := advance z (radix (k+1))
  if extra z k then advance y (radix k) else y

variable {z : Memory}

theorem Valid.probe (h : Valid z) (k : Nat) :
    (Mirror.stop z k).cells (tap z k)= !high z k ∧
    extra z k=(!(high z k == want z k)) := by
  have e : (Mirror.stop z k).cells (tap z k)= !high z k := by
    rw [Mirror.stop,length,Nat.add_comm,h.flip,high]
  exact ⟨e,by rw [extra,e];cases high z k <;> cases want z k <;> decide⟩

theorem cycles (z : Memory) (k : Nat) :
    grow z k=advance z (if extra z k then 3*radix k else 2*radix k) := by
  rw [grow,radix.double]
  split
  · rw [←advance.add,show radix k*2+radix k=3*radix k by omega]
  · rw [Nat.mul_comm]

theorem Valid.wide (h : Valid z) (k : Nat) :
    wait (grow z k) (k+1)=(if want z k then wait z k+radix k else wait z k) := by
  have g := wait.lt z k
  have same : wait (advance z (radix (k+1))) (k+1)=wait z (k+1) := by
    simpa only [Nat.mul_one] using h.repeat (k+1) 1
  have next := (h.after (radix (k+1))).phase (k+1) (radix k)
    (by rw [radix.double];omega)
  rw [same,wait.next z k,radix.double] at next
  rw [radix.double,wait.next z k] at same
  rw [grow,(h.probe k).2,radix.double]
  cases e : high z k <;> rw [e] at same next <;> cases want z k <;>
    simp at same next ⊢ <;> split at next <;> omega

theorem Valid.grow (h : Valid z) (k : Nat) :
    Valid (Mirror.grow z k) ∧ pin (Mirror.grow z k)=pin z ∧
    value (Mirror.grow z k) (k+1)=value z k := by
  have p : pin (Mirror.grow z k)=pin z := by rw [cycles,h.same]
  refine ⟨by rw [cycles];exact h.after _,p,?_⟩
  have g := wait.lt z k
  have t := h.immediate k
  rw [value,p,h.wide,value,want,radix.double]
  unfold reflect
  cases pin z
  · simp
  cases e : test z k <;> rw [e] at t <;> simp at t ⊢
  · rw [if_neg (by omega),if_neg t]
    omega
  rw [t]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
