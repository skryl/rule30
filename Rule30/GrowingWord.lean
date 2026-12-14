import Rule30.Sections

/-!
On a particular periodic suffix, the Rule 30 diagonal transducer is a
closed map on finite words. Each pass rewrites all the previous digits
and consumes four more digits from the suffix. The same phase of the
same infinite suffix is ready for the following pass.
-/
namespace Rule30.Diagonal.GrowingWord
open Sections

def one : Digit := (false,true)
def two : Digit := (true,false)
def three : Digit := (true,true)

def put (x : Digit) (u : Tape) : Tape
  | 0 => x
  | i+1 => u i

def append : List Digit → Tape → Tape
  | [], u => u
  | x::xs,u => put x (append xs u)

theorem append_join (v w : List Digit) (u : Tape) :
    append (v++w) u = append v (append w u) := by
  induction v with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,append,ih,append]

theorem inside (w : List Digit) (u : Tape) (i : Nat) (hi : i < w.length) :
    append w u i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons x w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem beyond (w : List Digit) (u : Tape) (i : Nat) :
    append w u (w.length+i) = u i := by
  induction w with
  | nil => simp [append]
  | cons x w ih => rw [List.length_cons,Nat.succ_add,append,put,ih]

/-- Every scan starts with the previous digit of output as its carry.
For a fresh word the initial carry is zero. -/
def scan (q : Digit) (u : Tape) : Tape := enc (classify q) u

theorem start (u : Tape) : turn u = scan zero u := by
  funext i
  unfold scan
  induction i with
  | zero => rfl
  | succ i ih => rw [turn,enc,ih]

theorem scan_put (q x : Digit) (u : Tape) :
    scan q (put x u) = put (send x q) (scan (send x q) u) := by
  have e (a b : Digit) : send a (digit (classify b)) = send a b := by
    rcases b with ⟨c,d⟩
    cases c <;> cases d <;> rfl
  funext i
  unfold scan
  cases i with
  | zero => exact e x q
  | succ i =>
    rw [put]
    induction i with
    | zero => rw [enc,enc,enc,put,put,e,e]
    | succ i ih => rw [enc,ih,enc,put]

def write : Digit → List Digit → List Digit
  | _, [] => []
  | q, x::xs => send x q :: write (send x q) xs

def last : Digit → List Digit → Digit
  | q, [] => q
  | q, x::xs => last (send x q) xs

theorem split (q : Digit) (w : List Digit) (u : Tape) :
    scan q (append w u) = append (write q w) (scan (last q w) u) := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => rw [append,scan_put,ih,write,last,append]

theorem length_write (q : Digit) (w : List Digit) :
    (write q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => rw [write,List.length_cons,List.length_cons,ih]

/-- Four new outputs. The first two identify which of the three
effective carry classes arrived at the old end of the word. -/
def more (q : Digit) : List Digit :=
  if q.1 then [three,one,two,two]
  else if q.2 then [one,three,two,two] else [zero,two,two,two]

@[simp] theorem length_more (q : Digit) : (more q).length = 4 := by
  unfold more
  split
  · rfl
  · split <;> rfl

/-- In the command stream the repeating digits are 0,2,1,1,3,2,2. -/
def stock (i : Nat) : Digit :=
  match i%7 with
  | 0 => zero
  | 1 => two
  | 2 | 3 => one
  | 4 => three
  | _ => two

theorem stock_period (i : Nat) : stock (i+7) = stock i := by
  simp [stock]

theorem fresh (q : Digit) : scan q stock = append (more q) stock := by
  have h (a b : Bool) (i : Fin 11) :
      scan (a,b) stock i.val = append (more (a,b)) stock i.val := by
    decide +revert +kernel
  have seven (i : Nat) : scan q stock (i+4+7) = scan q stock (i+4) := by
    induction i with
    | zero => rcases q with ⟨a,b⟩; cases a <;> cases b <;> rfl
    | succ i ih =>
      have e (j : Nat) : scan q stock (j+1) =
          send (stock (j+1)) (scan q stock j) := rfl
      rw [show i+1+4+7=i+4+7+1 by omega, e (i+4+7), ih, show i+1+4=i+4+1 by omega,
        e (i+4), show i+4+7+1=i+4+1+7 by omega,stock_period]
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i < 11
    · exact h q.1 q.2 ⟨i,lt⟩
    let j := i-11
    have eq : i=j+4+7 := by unfold j;omega
    rw [eq,seven,ih _ (by omega)]
    rw [show j+4+7=(more q).length+(j+7) by simp;omega,
      show j+4=(more q).length+j by simp;omega,beyond,beyond,stock_period]

def next (w : List Digit) := write zero w ++ more (last zero w)
def state (w : List Digit) : Nat → List Digit
  | 0 => w
  | n+1 => next (state w n)

/-- Exact closure on the *whole* infinite suffix. -/
theorem step (w : List Digit) :
    turn (append w stock) = append (next w) stock := by
  rw [start,split,fresh,next,append_join]

theorem forever (w : List Digit) (n : Nat) :
    powers (append w stock) n = append (state w n) stock := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,ih,step,state]

theorem growth (w : List Digit) (n : Nat) : (state w n).length = w.length+4*n := by
  induction n with
  | zero => simp [state]
  | succ n ih => simp [state,next,length_write,ih,Nat.mul_succ,Nat.add_assoc]


theorem last_join (v w : List Digit) (q : Digit) :
    last q (v++w) = last (last q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,last,ih,last]

/-- Appending one digit is enough to start an outward-moving boundary
for every possible preceding word. -/
def Active (w : List Digit) := (last zero w).1 = true

theorem armed (w : List Digit) : Active (w++[one]) := by
  rw [Active,last_join,last,last]
  generalize last zero w = q
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem block {w : List Digit} (h : Active w) :
    next w = write zero w ++ [three,one,two,two] := by
  unfold Active at h
  rw [next,more,if_pos h]

theorem again {w : List Digit} (h : Active w) : Active (next w) := by
  rw [Active,block h,last_join]
  generalize last zero (write zero w) = q
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem active {w : List Digit} (h : Active w) (n : Nat) : Active (state w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact again ih

/-- At and beyond index 2, the sequence 3122(0211322)... is periodic.
At index 1 it differs from its continuation by one actual bit. -/
private theorem seam :
    let u := append [three,one,two,two] stock
    u 1 = one ∧ u 8 = three ∧ ∀ i : Nat, 1 < i → u i = u (i+7) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  by_cases lt : i < 4
  · rcases show i=2 ∨ i=3 by omega with rfl | rfl <;> rfl
  let v := [three,one,two,two]
  have len : v.length = 4 := rfl
  rw [show i = v.length + (i-4) by omega, Nat.add_assoc,beyond,beyond,stock_period]

/-- This proves growth independently of how much tape we choose to
observe. The *last* failure of period seven advances by exactly four
positions per pass. -/
theorem boundary {w : List Digit} (h : Active w) (n : Nat) :
    let u := powers (append w stock) (n+1)
    let b := w.length+4*n+1
    u b = one ∧ u (b+7) = three ∧ ∀ i > b, u i = u (i+7) := by
  rw [forever,state,block (active h n),append_join]
  let v := write zero (state w n)
  have len : v.length = w.length + 4*n := (length_write _ _).trans (growth _ _)
  rw [← len]
  dsimp only
  rw [Nat.add_assoc,beyond,beyond]
  refine ⟨seam.1,seam.2.1,?_⟩
  intro i hi
  rw [show i = v.length+(i-v.length) by omega,Nat.add_assoc,beyond,beyond]
  exact seam.2.2 _ (by omega)

/-- The output representation admits an explicit left inverse at
every length. Deleting the last four digits and undoing the scan is
sufficient, even for words that did not start with a marker. -/
def unwind : Digit → List Digit → List Digit
  | _, [] => []
  | q, x::xs => takeBack x q :: unwind x xs

theorem unwind_write (q : Digit) (w : List Digit) : unwind q (write q w) = w := by
  induction w generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [write,unwind,ih]
    simp [takeBack,send,localRule,Bool.xor_assoc]

def prev (w : List Digit) := unwind zero (w.take (w.length-4))

theorem reversible (w : List Digit) : prev (next w) = w := by
  rw [prev,next,List.length_append,length_more,Nat.add_sub_cancel,List.take_left,unwind_write]

def recover (v : List Digit) : Nat → List Digit
  | 0 => v
  | n+1 => recover (prev v) n

theorem readback (w : List Digit) (n : Nat) : recover (state w n) n = w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,recover,reversible,ih]

end Rule30.Diagonal.GrowingWord
