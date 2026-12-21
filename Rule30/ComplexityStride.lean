import Rule30.Basic

/-!
A moving register on the four-site periodic background. Every two ticks
the observed interval moves one site west. Its eastern continuation is
unrestricted. A local condition on just the first three bits makes the
next interval independent of that continuation.
-/

namespace Rule30.Complexity.Stride
set_option Elab.async false

abbrev Frame := Nat → Bool

/-- Bits are numbered from east to west. -/
def Holds (x : Row) (u : Int) (v : Frame) : Prop :=
  ∀i : Nat, x (u-i)=v i

def tile (i : Nat) := decide (i%4=2)

def extend (w : Nat) (v : Frame) : Frame :=
  fun i => if i<w then v i else tile (i-w)

def loaded (x : Row) (u : Int) (w : Nat) (v : Frame) :=
  Holds x u (extend w v)

def guarded (v : Frame) := v 0 || (v 2 ^^ (v 1 || v 0))

def next (a b c d e : Bool) :=
  (e ^^ (d || c)) ^^ ((d ^^ (c || b)) || (c ^^ (b || a)))

def advance (v : Frame) : Frame := fun i =>
  next (v (i-1)) (v i) (v (i+1)) (v (i+2)) (v (i+3))

variable {x : Row} {u : Int} {v : Frame} {w : Nat}

theorem pair (x : Row) (u : Int) (i : Nat) :
    run x 2 (u-1-i)=next (x (u-i+1)) (x (u-i)) (x (u-(i+1:Nat)))
      (x (u-(i+2:Nat))) (x (u-(i+3:Nat))) := by
  unfold next
  simp only [run,step,localRule]
  rw [show u-1-i-1-1=u-↑(i+3:Nat) by omega,
      show u-1-i-1+1=u-↑(i+1:Nat) by omega,
      show u-1-i+1-1=u-↑(i+1:Nat) by omega,
      show u-1-i+1+1=u-i+1 by omega,
      show u-1-i-1=u-↑(i+2:Nat) by omega,
      show u-1-i+1=u-i by omega,
      show u-1-i=u-↑(i+1:Nat) by omega]

theorem shield (a b c d e : Bool) (h : (b || (d ^^ (c || b)))=true) :
    next a b c d e=next b b c d e := by
  decide +revert +kernel

theorem evolve (h : Holds x u v) (g : guarded v=true) :
    Holds (run x 2) (u-1) (advance v) := by
  intro i
  rw [pair,h,h,h,h]
  cases i with
  | zero => exact shield _ _ _ _ _ g
  | succ i =>
    rw [show u-↑(i+1:Nat)+1=u-i by omega,h]
    rfl

theorem lane (v : Frame) (w k : Nat) : extend w v (w+k)=tile k := by
  rw [extend,if_neg (by omega),Nat.add_sub_cancel_left]

theorem period (v : Frame) (w k : Nat) :
    advance (extend w v) (w+k)=tile k := by
  rw [advance,Nat.add_assoc w k 1,Nat.add_assoc w k 2,Nat.add_assoc w k 3,lane,lane,lane,lane]
  cases k with
  | zero =>
    generalize extend w v (w+0-1)=a
    cases a <;> rfl
  | succ k =>
    rw [show w+(k+1)-1=w+k by omega,lane]
    have d (i : Nat) : tile (k+i)=tile (k%4+i) := by
      unfold tile
      rw [Nat.add_mod k i 4,Nat.add_mod (k%4) i 4,Nat.mod_mod]
    have e : tile k=tile (k%4) := by unfold tile; rw [Nat.mod_mod]
    rw [show k+1+1=k+2 by omega,show k+1+2=k+3 by omega,
      show k+1+3=k+4 by omega,e,d 1,d 2,d 3,d 4]
    exact (by decide +kernel : ∀j : Fin 4,
      next (tile j.val) (tile (j.val+1)) (tile (j.val+2))
        (tile (j.val+3)) (tile (j.val+4))=tile (j.val+1)) ⟨k%4,by omega⟩

/-- A successful check covers the complete semi-infinite tail. -/
structure Turn (w : Nat) (v z : Frame) : Prop where
  safe : guarded (extend w v)=true
  image : ∀ i<w, advance (extend w v) i=z i

theorem Turn.result {z : Frame} (h : Turn w v z) (r : loaded x u w v) :
    loaded (run x 2) (u-1) w z := by
  intro i
  rw [evolve r h.safe]
  by_cases l : i<w
  · rw [h.image i l,extend,if_pos l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [period,lane]

def seed (w : Nat) (v : Frame) : Row := fun i =>
  if i≤0 then extend w v (-i).toNat else false

theorem start (w : Nat) (v : Frame) : loaded (seed w v) 0 w v := by
  intro i
  rw [seed,if_pos (by omega),show (-(0-(i:Int))).toNat=i by omega]

theorem west (v : Frame) (i : Int) (h : i≤-(w:Int)) :
    seed w v (i-4)=seed w v i := by
  rw [seed,seed,if_pos (by omega),if_pos (by omega),extend,extend,
    if_neg (by omega),if_neg (by omega),tile,tile]
  simp only [show (-(i-4)).toNat-w=((-i).toNat-w)+4 by omega,Nat.add_mod_right]

theorem east (w : Nat) (v : Frame) (i : Int) (h : 0<i) :
    seed w v i=false := if_neg (by omega)

theorem program {z : Nat → Frame} (h : ∀ j, Turn w (z j) (z (j+1)))
    (a : loaded x u w (z 0)) (j : Nat) :
    loaded (run x (2*j)) (u-j) w (z j) := by
  induction j with
  | zero => simpa [run]
  | succ j ih =>
    rw [Nat.mul_succ,run_add,show u-↑(j+1:Nat)=u-j-1 by omega]
    exact (h j).result ih

end Rule30.Complexity.Stride
