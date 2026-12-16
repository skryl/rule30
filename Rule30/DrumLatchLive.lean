import Rule30.DrumLatchPeriod

/-! Indefinite operation from a common western tape. Every periodic
round offers n+1 single-cell intervention sites. Using any one of
them swaps both the delivered bit and the state for the next round. -/
namespace Rule30.DrumLatch
open DrumMirror.Rail (Held copies code shift)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def west (n : Nat) : Row := fun i => code (copies (schedule n) (-i).toNat) i

def base (n : Nat) (b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west n i else if i<11 then (source 0 b).testBit i.toNat else tail (i-3)

def row (n : Nat) (b : Bool) (tail : Row) := shift (base n b tail) (-3)

def state (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => !(state b k)

def Live (n : Nat) (x : Row) (b : Bool) :=
  ∀ m, Held x (copies (schedule n) m) 11 (source 0 b)

variable {x : Row} {b : Bool} {n k : Nat}

theorem enough (n m : Nat) : m≤(copies (schedule n) m).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [copies,List.length_append,total,period]
    omega

theorem supply (n m : Nat) : DrumMirror.Rail.Tape (west n) (copies (schedule n) m) := by
  intro i lo hi
  let r := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (copies (schedule n) m) (copies (schedule n) r) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (copies (schedule n) r) (copies (schedule n) m) i
    (by have z := enough n r;unfold r at *;omega) hi
  rw [← DrumMirror.Rail.splitCopies] at a d
  rw [Nat.add_comm r m] at d
  exact d.symm.trans a

theorem live (n : Nat) (b : Bool) (tail : Row) : Live n (base n b tail) b := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply n m i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem Live.entrance (h : Live n x b) : Held x (schedule n++[]) 11 (source 0 b) := h 1

theorem Live.left (h : Live n x b) (i : Int) (hi : i<0) : x i=west n i :=
  (h (-i).toNat).tape i (by have z := enough n (-i).toNat;omega) hi

theorem Live.next (h : Live n x b) : Live n (advance x (period n)) (!b) := by
  intro m
  have z := (travel n b (x:=x) (ys:=copies (schedule n) m) (h (m+1))).2
  rw [size] at z
  exact z

theorem Live.epoch (h : Live n x b) (r : Nat) :
    Live n (advance x (period n*r)) (state b r) := by
  induction r with
  | zero => rw [Nat.mul_zero];exact h
  | succ r ih =>
    rw [Nat.mul_succ,add,state]
    exact ih.next

theorem Live.entry (h : Live n x b) (i : Nat) (l : i<period n) :
    Block (advance x i) (if i=lag n then b else false) := by
  have e := (travel n b h.entrance).1.get i (by rw [size];exact l)
  rw [DrumLatch.entry] at e
  exact e

theorem Live.arrival (h : Live n x b) : tap (advance x (lag n))=b := by
  have g := (h.entry (lag n) (by unfold period lag;omega)).1
  rwa [if_pos rfl] at g

theorem Live.emit (h : Live n x b) (l : k≤n) : light (advance x (5*k))=b :=
  beginAt (before h.entrance l)

theorem Live.trial (h : Live n x b) (l : k≤n) :
    let z := reverse (advance x (5*k))
    tap (advance z (5*(n-k)+3))=(!b) ∧ Live n (advance z (5*(n-k)+7)) b := by
  refine ⟨atArrival (altered (before h.entrance l)).1,?_⟩
  intro m
  have a : Held x (schedule n++copies (schedule n) m) 11 (source 0 b) := h (m+1)
  exact (altered (before a l)).2

theorem common (n : Nat) (a b : Bool) (x y : Row) (i : Int) (l : i < -3) :
    row n a x i=row n b y i := by
  rw [row,shift,base,if_pos (by omega),row,shift,base,if_pos (by omega)]

theorem exterior (n : Nat) (b : Bool) (tail : Row) (i : Int) (l : 8≤i) :
    row n b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -3-3=i by omega]

end Rule30.DrumLatch
