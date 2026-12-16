import Rule30.PentaTollEastStrikeGridFifoOrderRecord

/-! Exact command dates for the noncommuting program. An unused
optional position consumes a full slot without advancing the source.
A live final sequence runs at seven ticks per letter after the first
letter. The inverse formula does not take a command index. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

def date (d : Nat) : Bool → Script → Nat → Nat
  | _,[],n => if n=0 then 0 else 524288*d+7*n
  | q,a::s,n =>
    if a.face.valid q then
      if n=0 then 0 else 524288+date d (a.put q) s (n-1)
    else 524288+date d (a.put q) s n

def index (d : Nat) : Bool → Script → Nat → Nat
  | _,[],t => (t-524288*d)/7
  | q,a::s,t =>
    if t<524288 then 0
    else (if a.face.valid q then 1 else 0)+index d (a.put q) s (t-524288)

def slack (w : Word) := (atlas w).size-(compile w).length
def time (w : Word) := date (slack w) false (compile w)
def rank (w : Word) := index (slack w) false (compile w)

variable {q : Bool} {a : Op} {r : Script} {w v : Word} {d n t k : Nat}

theorem advance (e : a.face.valid q=true) :
    date d q (a::r) (n+1)=524288+date d (a.put q) r n := by
  rw [date,if_pos e,if_neg (by omega),Nat.add_sub_cancel]

theorem idle (e : a.face.valid q≠true) :
    date d q (a::r) n=524288+date d (a.put q) r n := by rw [date,if_neg e]

theorem inverse (d : Nat) (q : Bool) (r : Script) (n : Nat) :
    index d q r (date d q r n)=n := by
  induction r generalizing q n with
  | nil => rw [index,date];split <;> omega
  | cons a r ih =>
    by_cases e : a.face.valid q=true
    · cases n with
      | zero => rw [date,if_pos e,if_pos rfl,index,if_pos (by decide)]
      | succ n =>
        rw [advance e,index,if_neg (by omega),if_pos e,Nat.add_sub_cancel_left,ih,Nat.add_comm]
    rw [idle e,index,if_neg (by omega),if_neg e,Nat.add_sub_cancel_left,ih,Nat.zero_add]

theorem ordered (d : Nat) (q : Bool) (r : Script) (n : Nat) :
    date d q r n<date d q r (n+1) := by
  induction r generalizing q n with
  | nil => rw [date,date];split <;> split <;> omega
  | cons a r ih =>
    by_cases e : a.face.valid q=true
    · rw [advance e]
      cases n with
      | zero => rw [date,if_pos e,if_pos rfl];omega
      | succ n => rw [advance e];exact Nat.add_lt_add_left (ih _ _) _
    rw [idle e,idle e]
    exact Nat.add_lt_add_left (ih _ _) _

theorem later (d : Nat) (q : Bool) (r : Script) (n : Nat) :
    524288*min n r.length≤date d q r n := by
  induction r generalizing q n with
  | nil => simp
  | cons a r ih =>
    rw [List.length_cons]
    by_cases e : a.face.valid q=true
    · cases n with
      | zero => simp
      | succ n =>
        rw [advance e]
        have := ih (a.put q) n
        omega
    rw [idle e]
    have := ih (a.put q) n
    omega

theorem count (w : Word) (n : Nat) : rank w (time w n)=n := inverse _ _ _ _

theorem first (w : Word) : time w 0=0 := by
  cases w with
  | nil => rfl
  | cons b v => rw [time,commonPrefix,date];rfl

theorem successive (w : Word) (n : Nat) : time w n<time w (n+1) := ordered _ _ _ _

theorem afterInput (l : w.length≤n) : 524288*w.length≤time w n := by
  have := later (slack w) false (compile w) n
  have := extent w
  unfold time
  omega

theorem exactDate (l : w.length≤n) :
    524288*w.length≤time w n ∧ rank w (time w n)=n := ⟨afterInput l,count _ _⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
