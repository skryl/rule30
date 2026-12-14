import Rule30.RecurrentCoupleStep

/-!
A pulse train with arbitrary multiples of eight extra turns. The
short train uses 36 turns. The long train also retains all earlier
pairs, including their nonlinear gates, in the same row.
-/
namespace Rule30.Recurrent.Couple

def route : Nat → Bool
  | 0 => false
  | i+1 => !(route i)

def mult (w : Bool) : Nat := if w then 1660 else 1668
def gap (w : Bool) (k : Nat) := 128+mult w*Append.quotient k

theorem safe (w : Bool) (k : Nat) : Good (gap w k) := by
  have := Append.unit k
  cases w
  · change 32 ≤ 128+1668*Append.quotient k ∧ (128+1668*Append.quotient k)%8=4
    omega
  · change 32 ≤ 128+1660*Append.quotient k ∧ (128+1660*Append.quotient k)%8=4
    omega

theorem sync (w : Bool) (k : Nat) :
    13*gap w k + stage (!w) = stage w + mult w*Append.period k := by
  rw [Append.split]
  cases w <;> simp [gap,stage,mult] <;> omega

structure Schedule where
  epoch : Nat → Nat
  gap : Nat → Nat
  start : epoch 0 = 0
  add : ∀ i, epoch (i+1) = epoch i + gap i
  good : ∀ i, Good (gap i)

def short : Schedule where
  epoch i := 36*i
  gap _ := 36
  start := rfl
  add i := by omega
  good _ := by unfold Good; decide +kernel

def turns : Nat → Nat
  | 0 => 0
  | i+1 => turns i + gap (route i) (turns i)

def sparse : Schedule where
  epoch := turns
  gap i := gap (route i) (turns i)
  start := rfl
  add _ := rfl
  good _ := safe _ _

def tick (s : Schedule) (n : Nat) := 13*s.epoch n+stage (route n)-3
def base (s : Schedule) (i : Nat) : Int := 19*(s.epoch i:Int)
def row (x : Row) (s : Schedule) (n : Nat) := Ruler.frame x (tick s n)
def zoom (x : Row) (s : Schedule) (i : Nat) : Row := fun j => x (j-base s i)

def running (x : Row) (s : Schedule) (i : Nat) := zoom (row x s i) s i

theorem clean (w : Bool) : 3 ≤ stage w := by cases w <;> decide

theorem start (s : Schedule) : tick s 0 = 0 := by rw [tick,s.start];rfl

theorem next_tick (s : Schedule) (n : Nat) :
    tick s (n+1) = tick s n + (13*s.gap n+stage (!(route n))-stage (route n)) := by
  have := clean (route n)
  have := duration (route n)
  have := (s.good n).1
  rw [tick,tick,s.add,route]
  omega

theorem increment (n : Nat) :
    tick sparse (n+1) = tick sparse n+mult (route n)*Append.period (turns n) := by
  rw [next_tick]
  change tick sparse n + (13*gap (route n) (turns n) + stage (!(route n))-stage (route n)) = _
  rw [sync,Nat.add_sub_cancel_left]

theorem first_run (x : Row) (s : Schedule) : running x s 0 = x := by
  funext j
  simp only [running,zoom,row,start,Ruler.origin,base,s.start,Int.natCast_zero,
    Int.mul_zero,Int.sub_zero]

theorem next_run (x : Row) (s : Schedule) (i : Nat) :
    running x s (i+1) = advanceContact (running x s i) (route i) false (s.gap i) := by
  rw [travel _ _ (s.good i)]
  funext j
  unfold running zoom row
  rw [Line.translated_right,next_tick,Ruler.add]
  congr 1
  rw [base,base,s.add]
  omega

def state (p : Pair) : Nat → Pair
  | 0 => p
  | i+1 => source (law (state p i))

theorem contact (p : Pair) (s : Schedule) (n : Nat) :
    Live (running (input p) s n) (route n) ∧
    stored (running (input p) s n) (route n) = state p n := by
  induction n with
  | zero => rw [first_run]; exact ⟨begin p,independent p⟩
  | succ n ih =>
    have z := ih.1.next false (s.good n)
    rw [ih.1.read,Bool.xor_false,ih.2] at z
    rw [next_run,route,state]
    exact z

theorem writer (p : Pair) (s : Schedule) (n : Nat) :
    let z := running (input p) s n
    let bit := Ruler.frame z (24-stage (route n)) 38
    bit = law (stored z (route n)) ∧
    stored (running (input p) s (n+1)) (route (n+1)) = (bit,!bit) := by
  have a := (contact p s n).1
  have b := a.next false (s.good n)
  have f := a.read false
  rw [Bool.xor_false] at f
  rw [next_run,route]
  exact ⟨f,b.2⟩

end Rule30.Recurrent.Couple
