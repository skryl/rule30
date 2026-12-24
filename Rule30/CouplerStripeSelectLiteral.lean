import Rule30.CouplerStripeSelectRestore

/-! A finite chain consists solely of literal operands, one mode
bit per pair encoded with q, fixed delimiters, blank intervals,
an arbitrary spare word and the starting address. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

def span (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => span w k + 2*delay (lengthCode (span w k))

def size (z : List Bool) (xs : List Record) := span z.length xs.length
def stage (z : List Bool) (xs : List Record) := lengthCode (size z xs)
def ticks (z : List Bool) (xs : List Record) := delay (stage z xs)

def tape (z : List Bool) : List Record → Nat → Bool
  | [],j => z[j]?.getD false
  | r::xs,j => if j<size z xs then tape z xs j else (word r).testBit (j-size z xs)

def seed (z : List Bool) (xs : List Record) (b : Bool) : Row := fun j =>
  if j<0 then false else
  if j<↑(size z xs) then tape z xs j.toNat else
  if j=↑(size z xs) then b else decide (j=↑(size z xs)+1)

structure Chain (x : Row) (z : List Bool) (xs : List Record) (b : Bool) : Prop where
  entire : ∀j,j<size z xs → x (↑j)=tape z xs j
  command : Command x ↑(size z xs) b

variable {x : Row} {z : List Bool} {xs : List Record} {r : Record} {b : Bool}

theorem start (z : List Bool) (xs : List Record) (b : Bool) : Chain (seed z xs b) z xs b := by
  constructor
  · intro j l
    rw [seed,if_neg (by omega),if_pos (by omega),show (j:Int).toNat=j by omega]
  constructor
  · rw [seed,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true rfl]

theorem finite (z : List Bool) (xs : List Record) (b : Bool) (j : Int)
    (h : j<0 ∨ ↑(size z xs)+1<j) : seed z xs b j=false := by
  unfold seed
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem grow (z : List Bool) (r : Record) (xs : List Record) :
    size z (r::xs)=size z xs+2*ticks z xs := by
  rw [size,List.length_cons,span]
  rfl

theorem Chain.ready (h : Chain x z (r::xs) b) :
    Ready x ↑(size z xs) (stage z xs) r b := by
  constructor
  · intro k l
    rw [←Int.natCast_add,h.entire _ (by rw [grow];unfold ticks;omega),
      tape,if_neg (by omega),Nat.add_sub_cancel_left]
  have g := h.command
  rw [grow,Int.natCast_add,Int.natCast_mul] at g
  exact g

theorem Chain.remaining (h : Chain x z (r::xs) b) (j : Nat) (l : j<size z xs) :
    right x (ticks z xs) (↑j)=x (↑j) := by
  exact h.ready.loaded.restore _ (by omega) (by omega)

theorem Chain.step (h : Chain x z (r::xs) b) :
    Chain (right x (ticks z xs)) z xs (emit r b) := by
  refine ⟨?_,h.ready.contact.1⟩
  intro j l
  rw [h.remaining j l,h.entire _ (by rw [grow];omega),tape,if_pos l]

end Rule30.WriteChain.Select
