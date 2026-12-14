import Rule30.TwiceChange

/-!
Separate the lowest digit from the higher stream. The two borrows
below are those of the two successive differences. In particular
the second borrow is computed on the first result.
-/
namespace Rule30.Twice
open Diamond (Digits borrow difference number)
open Diagonal.Packets.Ground (right)

def rest (d : Digits) : Digits := fun i => d (i+1)
def dec (d : Digits) := difference d true

theorem first_borrow (d : Digits) (k : Nat) :
    borrow d true (k+1)=early (d 0) (borrow (rest d) true k) := by
  induction k with
  | zero =>
    rw [carry_step]
    change carry (d 0) true=early (d 0) true
    cases d 0 <;> rfl
  | succ k ih =>
    rw [carry_step,ih,carry_step]
    change carry (d (k+1)) (early (d 0) (borrow (rest d) true k))=
      early (d 0) (carry (d (k+1)) (borrow (rest d) true k))
    cases d 0 <;> cases borrow (rest d) true k <;> rfl

theorem second_borrow (d : Digits) (k : Nat) :
    borrow (dec d) true (k+1)=late (d 0) (borrow (rest d) true k) := by
  induction k with
  | zero =>
    rw [carry_step]
    change carry (d 0 ^^ true) true=late (d 0) true
    cases d 0 <;> rfl
  | succ k ih =>
    rw [carry_step,ih,carry_step]
    change carry (d (k+1) ^^ borrow d true (k+1)) (late (d 0) (borrow (rest d) true k))=
      late (d 0) (carry (d (k+1)) (borrow (rest d) true k))
    rw [first_borrow]
    cases d 0 <;> cases borrow (rest d) true k <;> cases d (k+1) <;> rfl

def dense (d : Digits) := seed (d 0) (rest d)

def digit : Nat → Int
  | 0 => 24
  | k+1 => addr k

def phase : Nat → Nat
  | 0 => 0
  | k+1 => clock k

theorem original (d : Digits) (i : Nat) : dense d (digit i)=d i := by
  cases i with
  | zero => exact (raw_input (d 0) (rest d) 0).1
  | succ k => exact (raw_input (d 0) (rest d) k).2

theorem sequential (d : Digits) (i : Nat) :
    Write (dense d) (phase i) (digit i) (d i)
      (borrow d true i) (borrow (dec d) true i) := by
  cases i with
  | zero => exact low (d 0) (rest d)
  | succ k =>
    rw [first_borrow,second_borrow]
    exact (high (d 0) (rest d) k).toWrite

theorem resident (d : Digits) (k : Nat) :
    Bit (dense d) (clock k) (addr k) (d (k+1))
      (borrow d true (k+1)) (borrow (dec d) true (k+1)) := by
  rw [first_borrow,second_borrow]
  exact high (d 0) (rest d) k

def read (r : Row) (h : Nat) : Digits := fun i =>
  right r (phase i+h) (digit i)

theorem pipeline (d : Digits) :
    read (dense d) 196=d ∧
    read (dense d) 204=dec d ∧
    read (dense d) 216=dec (read (dense d) 204) := by
  have h : read (dense d) 204=dec d := funext (fun i => (sequential d i).first)
  rw [h]
  exact ⟨funext (fun i => (sequential d i).old),rfl,
    funext (fun i => (sequential d i).second)⟩

theorem first_link (d : Digits) (i : Nat) :
    right (dense d) (clock i+203) (addr i+2)=
      (borrow d true i && read (dense d) 204 i) := by
  rw [(resident d i).firstBorrow,Diamond.next_borrow,(pipeline d).2.1]
  rfl

theorem second_link (d : Digits) (i : Nat) :
    right (dense d) (clock i+203) (addr i+10)=
      (borrow (read (dense d) 204) true i && read (dense d) 216 i) := by
  rw [(resident d i).secondBorrow,Diamond.next_borrow,(pipeline d).2.2,
    (pipeline d).2.1]
  rfl

end Rule30.Twice
