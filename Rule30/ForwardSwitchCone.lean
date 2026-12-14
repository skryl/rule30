import Rule30.ForwardBalance

/-!
The first ray after the driving prefix selects B or C. The written
bit selects D or E. Observe the five rays using two overlapping
four-ray cones.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through)

structure Frame where
  raw : Cells
  e : Bool
  deriving DecidableEq, Repr

def Frame.low (v : Frame) : Triple := take v.raw
def Frame.data (v : Frame) : Pair := ⟨v.raw.b,v.raw.c⟩
def Frame.targets (v : Frame) : Pair := ⟨v.raw.d,v.e⟩
def Frame.tail (v : Frame) : Cells := ⟨v.raw.b,v.raw.c,v.raw.d,v.e⟩

def frame (x : Tape) (d : Nat) : Frame := ⟨cells x d,x (d+5)⟩

def join (w : Nat) (a : Bool) := (w <<< 1) ||| a.toNat

def origin (a : Bool) (v : Cells) : Cells := ⟨a,v.a,v.b,v.c⟩

def observe (p : Fin 32) (a : Bool) (j : Fin 16) (t : Nat) : Frame :=
  let w := ForwardCarry.driver p true
  ⟨sample w (origin a (bits j.val)).index t,
    (sample (join w a) j t).d⟩

variable {x y : Tape} {d w : Nat} {s : Place}

theorem frame_low (x : Tape) (d : Nat) : (frame x d).low=read x d := rfl

theorem frame_tail (x : Tape) (d : Nat) : (frame x d).tail=cells x (d+1) := rfl

theorem frame_same (h : Through x y (d+5)) : frame x d=frame y d := by
  rw [frame,frame,cells_same (h.short (show d+4≤d+5 by omega)),h (d+5) (by omega)]

theorem joined (h : Cone x d w 4260) : Cone x (d+1) (join w (x (d+1))) 4260 := by
  intro i b
  rw [join,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases i with
  | zero => cases t : x (d+1) <;> simp [t]
  | succ i =>
    have f : (x (d+1)).toNat<2^(i+1) := by
      have := Nat.lt_two_pow_self (n:=i+1)
      cases x (d+1) <;> simp <;> omega
    rw [Nat.testBit_lt_two_pow f,decide_eq_true (by omega),Bool.true_and,Bool.or_false,
      show d+1-(i+1)=d-i by omega,Nat.add_sub_cancel]
    exact h _ (by omega)

theorem observed (h : Arm x s true) (t : Nat) (b : t≤2128) :
    let z := steps x s.flight
    frame (steps x (s.flight+t)) s.d=observe s.code (z (s.d+1))
      (cells z (s.d+1)).index t := by
  have := h.range
  rw [steps_add]
  dsimp only [observe]
  rw [decode]
  have m := joined h.cone
  have k := m.observe (by omega) (by omega) t (by omega)
  rw [frame, h.cone.observe (by omega) (by omega) t (by omega)]
  exact congrArg (Frame.mk _) (congrArg Cells.d k)

end Rule30.ForwardSwitch
