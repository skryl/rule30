import Rule30.DoubleTapeProbeMirrorValue

/-! A one-site reversal. Calibrate, run to zero, change one pin,
calibrate again, run to that zero and replay the first measured
distance. The intervening evolution is uninterrupted. Timing and
the intervention are external. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def length (z : Memory) (k : Nat) := radix k+wait z k
def stop (z : Memory) (k : Nat) := advance z (length z k)
def cross (z : Memory) (k : Nat) := setPin (stop z k) (!pin z)
def reverse (z : Memory) (k : Nat) := advance (stop (cross z k) k) (wait z k)
def turn (z : Memory) (k : Nat) (b : Bool) := if b=pin z then z else reverse z k
def step (z : Memory) (k : Nat) (b : Bool) := advance (turn z k b) 1

variable {z : Memory} {k : Nat}

theorem Valid.calibrate (h : Valid z) (k : Nat) :
    (∀ i<k, radix i≤radix k ∧
      Rightmost (advance z (radix i)).cells z.cells (tap z i)) ∧
    (∀ t, tap (advance z (radix k)) t=tap z t) ∧
    (∀ s<wait z k, test (advance z (radix k+s)) k=false) ∧ test (stop z k) k=true := by
  have a : wait (advance z (radix k)) k=wait z k := by
    simpa only [Nat.mul_one] using h.repeat k 1
  refine ⟨fun i l => ⟨?_,h.change i⟩,h.stable _,?_,?_⟩
  · exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))
  · intro s l
    rw [advance.add]
    exact (h.after _).first _ _ (by rw [a];exact l)
  rw [stop,length,advance.add,←a]
  exact (h.after _).arrive k

theorem Valid.stop (h : Valid z) (k : Nat) :
    Valid (Mirror.stop z k) ∧ pin (Mirror.stop z k)=pin z ∧ test (Mirror.stop z k) k=true :=
  ⟨h.after _,h.same _,(h.calibrate k).2.2.2⟩

theorem Valid.cross (h : Valid z) (k : Nat) :
    Valid (Mirror.cross z k) ∧ pin (Mirror.cross z k)= !pin z ∧
    ∀ j, (Mirror.cross z k).cells j≠(Mirror.stop z k).cells j ↔ j= -1 := by
  have g := h.stop k
  refine ⟨g.1.set _,setPin.pin ..,fun j => ?_⟩
  rw [Mirror.cross,setPin.single g.1,g.2.1]
  simp

theorem Valid.reverse (h : Valid z) (k : Nat) :
    Valid (Mirror.reverse z k) ∧ pin (Mirror.reverse z k)= !pin z ∧
    value (Mirror.reverse z k) k=value z k := by
  have q := h.cross k
  obtain ⟨a,b,e⟩ := q.1.stop k
  have r := b.trans q.2.1
  refine ⟨a.after _,(a.same _).trans r,?_⟩
  rw [Mirror.reverse,a.back k _ (wait.lt ..) e,r,value]
  cases pin z <;> rfl

theorem Valid.turn (h : Valid z) (k : Nat) (b : Bool) :
    Valid (Mirror.turn z k b) ∧ pin (Mirror.turn z k b)=b ∧
    value (Mirror.turn z k b) k=value z k := by
  rw [Mirror.turn]
  split
  next e => exact ⟨h,e.symm,rfl⟩
  next e =>
    have r := h.reverse k
    exact ⟨r.1,r.2.1.trans ((show ∀ p q : Bool, p≠q → (!q)=p by decide) _ _ e),r.2.2⟩

theorem Valid.step (h : Valid z) (k : Nat) (b : Bool) :
    Valid (Mirror.step z k b) ∧ pin (Mirror.step z k b)=b ∧
    value (Mirror.step z k b) k=move b (radix k) (value z k) := by
  obtain ⟨r,a,q⟩ := h.turn k b
  exact ⟨r.after _,(r.same _).trans a,by rw [Mirror.step,r.one,a,q]⟩

theorem straight (z : Memory) (k : Nat) : step z k (pin z)=advance z 1 := by
  rw [step,turn,if_pos rfl]

theorem reversal (z : Memory) (k : Nat) :
    let first := length z k
    let last := length (cross z k) k+wait z k+1
    first+last<5*radix k ∧
    step z k (!pin z)=advance (setPin (advance z first) (!pin z)) last := by
  dsimp only
  refine ⟨?_,?_⟩
  · have a := wait.lt z k
    have b := wait.lt (cross z k) k
    unfold length
    omega
  rw [step,turn,if_neg (by simp),reverse,stop,←advance.add,←advance.add]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
