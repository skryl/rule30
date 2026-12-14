import Rule30.TwinCore

/-! A compact finite encoder with three single-cell inputs per packet. -/
namespace Rule30.Twin
open RingScan

abbrev Program := Nat → Op
abbrev Masks := Nat → Mask

def index (k : Nat) := 7+42*k
def width (n : Nat) := index n

def seed (p : Program) (n : Nat) (v : Bool) : Tape := fun i =>
  if i<7 then header v i
  else if i<width n then code (p ((i-7)/42)) ((i-7)%42)
  else false

def edit₁ (t : Masks) (n : Nat) (x : Tape) : Tape := fun i =>
  if i<7 ∨ width n≤i then x i
  else let q := t ((i-7)/42)
       patch ((i-7)%42) q.first q.copy (x i)

def edit₂ (t : Masks) (n : Nat) (y : Tape) : Tape := fun i =>
  if i<7 ∨ width n≤i then y i
  else let q := t ((i-7)/42)
       later ((i-7)%42) q.second q.next (y i)

def carry (p : Program) (t : Masks) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => result (p k) (t k) (carry p t v k)

def one (p : Program) (t : Masks) (n : Nat) (v : Bool) :=
  edit₁ t n (scan (seed p n v))

def two (p : Program) (t : Masks) (n : Nat) (v : Bool) :=
  edit₂ t n (scan (one p t n v))

def current (p : Program) (t : Masks) (n : Nat) (v : Bool) (i : Nat) : Triple :=
  ⟨state (seed p n v) i,state (one p t n v) i,state (two p t n v) i⟩

variable {n k i : Nat} (p : Program) (t : Masks) (v : Bool)

theorem raw_tail (h : width n≤i) : seed p n v i=false := by
  unfold width index at h
  rw [seed,if_neg (by omega),if_neg (by unfold width index;omega)]

theorem site (h : k<n) (a : i<42) : index k+i<width n := by
  unfold index width
  unfold index
  omega

theorem next_index (k : Nat) : index (k+1)=index k+42 := by
  unfold index;omega

theorem raw_cell (h : k<n) (a : i<42) : seed p n v (index k+i)=code (p k) i := by
  rw [seed,if_neg (by unfold index;omega),if_pos (site h a),
      show (index k+i-7)/42=k by unfold index;omega,
      show (index k+i-7)%42=i by unfold index;omega]

theorem edit_first (x : Tape) (h : k<n) (a : i<42) :
    edit₁ t n x (index k+i)=patch i (t k).first (t k).copy (x (index k+i)) := by
  rw [edit₁,if_neg (by have := site h a;unfold index at *;omega),
      show (index k+i-7)/42=k by unfold index;omega,
      show (index k+i-7)%42=i by unfold index;omega]

theorem edit_second (x : Tape) (h : k<n) (a : i<42) :
    edit₂ t n x (index k+i)=later i (t k).second (t k).next (x (index k+i)) := by
  rw [edit₂,if_neg (by have := site h a;unfold index at *;omega),
      show (index k+i-7)/42=k by unfold index;omega,
      show (index k+i-7)%42=i by unfold index;omega]

theorem first_carrier (n : Nat) (a : i≤7) : current p t n v i=lead v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lead,← ih (by omega)]
    unfold current
    rw [state,state,state,one,two,edit₁,if_pos (.inl (by omega)),edit₂,
      if_pos (.inl (by omega)),scan,scan,state,state,seed,if_pos (by omega)]
    rw [one,edit₁,if_pos (.inl (by omega)),scan,state,seed,if_pos (by omega)]
    rfl

theorem block_read (h : k<n) (a : i≤42)
    (entry : current p t n v (index k)=ready (carry p t v k)) :
    current p t n v (index k+i)=read (p k) (t k) (carry p t v k) i := by
  induction i with
  | zero => exact entry
  | succ i ih =>
    rw [← Nat.add_assoc,read,← ih (by omega)]
    unfold current
    rw [state,state,state,one,two,edit_first _ _ h (by omega),
      edit_second _ _ h (by omega),scan,scan,state,state,raw_cell _ _ h (by omega)]
    rw [one,edit_first _ _ h (by omega),scan,state,raw_cell _ _ h (by omega)]
    rfl

end Rule30.Twin
