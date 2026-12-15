import Rule30.ForwardLoomLiftSource

/-! One compiler handles every delay. Count only the leading U
frames to recover the fixed spacing. Neither leading D nor E is
sent to the physical comparison script. -/
namespace Rule30.SparseTag.Lift
open Duel (tag copies unit)
open Depth (group)

def spacing (w : Bits) := Duel.count unit w.length w+1
def depth (w : Bits) := (spacing w).log2

def thin : Line → Line
  | _::a::xs => a::thin xs
  | _ => []

def extract : Nat → Line → Line
  | 0,xs => xs
  | d+1,xs => extract d (thin xs)

def decode (w : Bits) :=
  (extract (depth w) (Books.extract (w.length/14) w)).tail.dropLast

theorem compressed (d : Nat) (xs : Line) : extract d (raise d xs)=xs := by
  have h (u : Line) : thin (space u)=u := by
    induction u with
    | nil => rfl
    | cons a u ih => exact congrArg (a::·) ih
  induction d with
  | zero => rfl
  | succ d ih => rw [raise,extract,h,ih]

theorem written (u : Line) : Books.extract ((inputs u).length/14) (inputs u)=u := by
  rw [widthIn,show 14*u.length/14=u.length by omega]
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : (frame a).length=14 ∧ Books.recognize (frame a)=a := by
      cases a with
      | none => decide
      | some b => cases b <;> decide
    rw [show inputs (a::u)=frame a++inputs u from rfl,
      List.length_cons,Books.extract,←h.1,List.take_left,List.drop_left,ih,h.2]

variable (d : Nat) (xs : Line) (b : Bool)

theorem split : raw d xs b=inputs (group (2^d-1))++
    (frame (tag b)++inputs (raise d (Books.tail xs))) := by
  rw [raw,Books.line,show tag b::Books.tail xs=[tag b]++Books.tail xs from rfl,
    spread,one]
  simp [inputs]

theorem measured : spacing (raw d xs b)=2^d := by
  have h (n : Nat) : inputs (group n)=Duel.copies unit n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (unit++·) ih
  have := Nat.two_pow_pos d
  have a : 2^d≤2^d*(xs.length+2) := Nat.le_mul_of_pos_right _ (by omega)
  have f : (frame (tag b)).length=14 ∧ frame (tag b)≠unit := by cases b <;> decide
  rw [spacing,length,split,h,Duel.repeatCount _ _ (show unit.length=14 from rfl)
    f.1 f.2 _ _ _ (by unfold size;omega)]
  omega

theorem recovered : depth (raw d xs b)=d := by rw [depth,measured,Nat.log2_two_pow]

theorem decoded : decode (raw d xs b)=xs := by
  rw [decode,recovered,raw,written,compressed]
  simp [Books.line,Books.tail]

end Rule30.SparseTag.Lift
