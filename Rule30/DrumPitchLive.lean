import Rule30.DrumPitchPeriod

/-! Indefinitely repeated physical slots on common stock. -/
namespace Rule30.DrumPitch
open DrumMirror.Rail (Held copies code shift)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def west (n : Nat) (v : Bool) : Row := fun i => code (copies (schedule n v) (-i).toNat) i

def base (n : Nat) (v : Bool) (b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west n v i else if i<12 then (source 0 b).testBit i.toNat else tail (i-4)

def row (n : Nat) (v : Bool) (b : Bool) (tail : Row) := shift (base n v b tail) (-4)

def state (v b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => xor (state v b k) v

def Live (n : Nat) (v : Bool) (x : Row) (b : Bool) :=
  ∀ m, Held x (copies (schedule n v) m) 12 (source 0 b)

variable {x : Row} {v b : Bool} {n k : Nat}

theorem enough (n : Nat) (v : Bool) (m : Nat) : m≤(copies (schedule n v) m).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [copies,List.length_append,total,period]
    omega

theorem supply (n : Nat) (v : Bool) (m : Nat) : DrumMirror.Rail.Tape (west n v) (copies (schedule n v) m) := by
  intro i lo hi
  let r := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (copies (schedule n v) m) (copies (schedule n v) r) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (copies (schedule n v) r) (copies (schedule n v) m) i
    (by have z := enough n v r;unfold r at *;omega) hi
  rw [← DrumMirror.Rail.splitCopies] at a d
  rw [Nat.add_comm r m] at d
  exact d.symm.trans a

theorem live (n : Nat) (v : Bool) (b : Bool) (tail : Row) : Live n v (base n v b tail) b := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply n v m i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem Live.entrance (h : Live n v x b) : Held x (schedule n v++[]) 12 (source 0 b) := h 1

theorem Live.left (h : Live n v x b) (i : Int) (hi : i<0) : x i=west n v i :=
  (h (-i).toNat).tape i (by have z := enough n v (-i).toNat;omega) hi

theorem Live.next (h : Live n v x b) : Live n v (advance x (period n)) (xor b v) := by
  intro m
  have a : Held x (schedule n v++copies (schedule n v) m) 12 (source 0 b) := h (m+1)
  exact (travel a).2

theorem Live.epoch (h : Live n v x b) (r : Nat) :
    Live n v (advance x (period n*r)) (state v b r) := by
  induction r with
  | zero => rw [Nat.mul_zero]; exact h
  | succ r ih =>
    rw [Nat.mul_succ,add,state]
    exact ih.next

theorem Live.entry (h : Live n v x b) (i : Nat) (l : i<5*n+4) :
    Block (advance x i) (if i=0 then b else false) := by
  have e := (travel h.entrance).1.get i (by rw [size];exact l)
  cases i with
  | zero => exact e
  | succ i => simpa [pins] using e

theorem Live.arrival (h : Live n v x b) : tap x=b :=
  (h.entry 0 (by omega)).1

theorem Live.phaseZero (h : Live n v x b) : packet x 0 := by
  have u := incoming (b:=b) (g:=0) h.entrance.data
  rwa [show phase 0 b=0 by cases b <;> rfl] at u

theorem Live.emit (h : Live n v x b) (l : k<n) : light (advance x (issueAt k))=b :=
  DrumPitch.emit (before h.entrance l)

theorem Live.trial (h : Live n v x b) (l : k<n) :
    Live n v (advance (reverse (advance x (issueAt k))) (5*(n-k-1)+5)) (xor (!b) v) := by
  intro m
  have a : Held x (schedule n v++copies (schedule n v) m) 12 (source 0 b) := h (m+1)
  exact altered (before a l)

theorem singleBit (n : Nat) (v : Bool) (tail : Row) (i : Int) (l : i≠-1) :
    row n v true tail i=row n v false tail i := by
  rw [row,shift,row,shift,base,base]
  split
  · rfl
  split
  · have h : ∀ j : Fin 12, j.val≠3 →
        (source 0 true).testBit j.val=(source 0 false).testBit j.val := by decide +kernel
    exact h ⟨(i- -4).toNat,by omega⟩ (by change (i- -4).toNat≠3;omega)
  rfl

theorem exterior (n : Nat) (v b : Bool) (tail : Row) (i : Int) (l : 8≤i) :
    row n v b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -4-4=i by omega]

end Rule30.DrumPitch
