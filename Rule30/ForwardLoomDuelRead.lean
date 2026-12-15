import Rule30.ForwardLoomDuelSource

/-! Read the two run lengths from opposite ends. Each scan
stops at the middle D, without looking into the other operand. -/
namespace Rule30.SparseTag.Duel

def unit := frame (some true)
def cut := frame (some false)

def copies (p : Bits) : Nat → Bits
  | 0 => []
  | m+1 => p++copies p m

def leftBlock (b : Bool) (m : Nat) := frame (tag b)++copies unit (m+1)++cut
def rightBlock (n : Nat) := copies unit n++frame none

theorem expanded (m n : Nat) (b : Bool) :
    raw m n b=leftBlock b m++rightBlock n := by
  have u (a : Nat) : inputs (letters (units a))=copies unit a := by
    induction a with
    | zero => rfl
    | succ a ih => exact congrArg (unit++·) ih
  have c := u (m+1)
  have d := u n
  unfold inputs letters at c d
  simp only [raw,inputs,line,closed,letters,terms,body,List.map_append,List.map_cons,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    c,d,leftBlock,rightBlock,cut,List.append_assoc]

theorem backwards (p : Bits) (m : Nat) :
    (copies p m).reverse=copies p.reverse m := by
  have last (q : Bits) (i : Nat) : copies q i++q=copies q (i+1) := by
    induction i with
    | zero => simp [copies]
    | succ i ih => rw [copies,List.append_assoc,ih,←copies]
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,List.reverse_append,ih,last]

def count (p : Bits) : Nat → Bits → Nat
  | 0,_ => 0
  | a+1,w => if w.take 14=p then count p a (w.drop 14)+1 else 0

theorem repeatCount (p d : Bits) (len : p.length=14) (endLen : d.length=14) (stop : d≠p)
    (m : Nat) (w : Bits) (a : Nat) (h : m<a) :
    count p a (copies p m++(d++w))=m := by
  induction m generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      rw [copies,List.nil_append,count,←endLen,List.take_left,if_neg stop]
  | succ m ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [copies,List.append_assoc,count,←len,List.take_left,List.drop_left,
        if_pos rfl,ih a (by omega)]

def leftCount (w : Bits) := count unit w.length (w.drop 14)-1
def rightCount (w : Bits) := count unit.reverse w.length (w.reverse.drop 14)
def flag (w : Bits) := decide (w.take 14=frame none)

variable (m n : Nat) (b : Bool)

theorem leftValue : leftCount (raw m n b)=m := by
  have h : (frame (tag b)).length=14 := by cases b <;> decide
  rw [leftCount,length,expanded,leftBlock,List.append_assoc,List.append_assoc,
    ←h,List.drop_left]
  rw [repeatCount unit cut (by decide) (by decide) (by decide) _ _ _ (by unfold size;omega)]
  omega

theorem rightValue : rightCount (raw m n b)=n := by
  have h : (frame none).reverse.length=14 := by decide
  rw [rightCount,length,expanded,leftBlock,rightBlock,List.reverse_append,List.reverse_append,
    List.reverse_append,List.append_assoc,←h,List.drop_left,backwards]
  exact repeatCount _ _ (by decide) (by decide) (by decide) _ _ _ (by unfold size;omega)

theorem flagValue : flag (raw m n b)=b := by
  have h : (frame (tag b)).length=14 := by cases b <;> decide
  rw [flag,expanded,leftBlock,List.append_assoc,List.append_assoc,←h,List.take_left]
  cases b <;> decide

end Rule30.SparseTag.Duel
