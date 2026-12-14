import Rule30.Odometer
import Rule30.ZeroTest

/-!
A countdown and a register of arbitrary precision on one Rule 30 row.
The total shift of the register is the number of units counted, including
the final increment before the first zero. No intervention is required.
-/
namespace Rule30.Accumulator
open Arithmetic Packet Countdown
open Preload (Before Scheduled)
open Weighted (Op Q cells)
open CountRail (beats)

def pair (g : Nat) : Signal := (g.testBit 0, g.testBit 1)

def signals (g : Nat) : Nat → List Signal
  | 0 => []
  | t+1 => signals g t ++ [pair (evolve g t)]

def stream : Nat → List Signal
  | 0 => []
  | k+1 => stream k ++ signals (phase k) 12

theorem length (k : Nat) : (stream k).length = 12*k := by
  have count (g t : Nat) : (signals g t).length = t := by
    induction t <;> simp_all [signals]
  induction k <;> simp_all [stream,Nat.mul_succ]

theorem stream_add (n k : Nat) : stream (32*n+k) = stream (32*n) ++ stream k := by
  induction k with
  | zero => simp [stream]
  | succ k ih => rw [← Nat.add_assoc,stream,ih,Countdown.cycle,stream,List.append_assoc]

/-- The leftmost 1 is k+1 sites to the left of the clock. -/
def Front (v : Tape) (k : Nat) := v k = true ∧ ∀ i > k, v i = false

theorem Front.next {v : Tape} {k : Nat} (h : Front v k) (s : Signal) :
    Front (act s v) (k+2) := by
  constructor
  · rw [act,drive,h.1,h.2 _ (by omega),Bool.or_true]
    rfl
  · rintro (_|_|i) hi
    · omega
    · omega
    · rw [act,drive,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
      rfl

theorem Front.many {v : Tape} {k : Nat} (h : Front v k) (w : List Signal) :
    Front (scan w v) (k+2*w.length) := by
  induction w generalizing v k with
  | nil => simpa using h
  | cons s w ih =>
    rw [List.length_cons,show k+2*(w.length+1)=k+2+2*w.length by omega]
    exact ih (h.next s)

theorem first (k : Nat) : ∃ w, stream (k+1) = (true,false) :: w := by
  induction k with
  | zero =>
    refine ⟨(stream 1).tail,?_⟩
    rfl
  | succ k ih =>
    obtain ⟨w,e⟩ := ih
    rw [stream,e,List.cons_append]
    exact ⟨_,rfl⟩

theorem front (n : Nat) (pos : 0 < n) :
    Front (scan (stream n) Odometer.blank) (24*n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨w,e⟩ := first n
    have l := length (n+1)
    rw [e,List.length_cons] at l
    rw [e, show 24*(n+1)-1 = 1+2*w.length by omega]
    have start : Front (act (true,false) Odometer.blank) 1 := by
      refine ⟨rfl,?_⟩
      rintro (_|_|i) hi
      · omega
      · omega
      · rfl
    exact start.many w

theorem steps (m : Nat) (v : Tape) :
    iterate (scan (stream 32)) m v = scan (stream (32*m)) v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,stream_add,scan_append,iterate]
    exact congrArg (scan (stream 32)) ih

def clock : Odometer.Clock where
  step := scan (stream 32)
  lawful := packet _
  bound := fun i => 768*2^i-1
  live := by
    intro i
    rw [steps,show 768*2^i-1=24*(32*2^i)-1 by omega]
    exact (front _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).1

def observe := scan (stream 3)
def width (n : Nat) := clock.tap (n-1)+1

theorem size (n : Nat) : width n ≤ 768*2^(n-1) := by
  have p : clock.tap (n-1) ≤ 768*2^(n-1)-1 := clock.bounded (n-1)
  have pos : 0 < 2^(n-1) := Nat.pow_pos (by decide)
  unfold width
  omega

theorem contains (i n : Nat) (hi : i < n) : clock.tap i < width n := by
  unfold width
  by_cases e : i = n-1
  · rw [e]; omega
  exact Nat.lt_succ_of_lt (clock.increasing (by omega))

variable {x : Row} {a : Int} {v : Tape} {g t n : Nat}

theorem next (h : Before x a n v) (b : Has x a 2 g) :
    Before (step x) (a+1) n (act (pair g) v) := by
  have near : x a = g.testBit 0 := by simpa using (b 0 (by decide)).symm
  have far : x (a+1) = g.testBit 1 := (b 1 (by decide)).symm
  intro i hi
  rw [step,localRule,act,show a+1-1-↑i-1=a-1-↑i by omega,h i hi]
  match i with
  | 0 => simp [drive,pair,near,far]
  | 1 =>
    rw [drive,show a+1-1-↑(1:Nat)=a-1-↑(0:Nat) by omega,
      show a-1-↑(0:Nat)+1=a by omega,h 0 (by omega),near]
    rfl
  | i+2 =>
    rw [drive,show a+1-1-↑(i+2)=a-1-↑(i+1) by omega,
      show a-1-↑(i+1)+1=a-1-↑i by omega,h _ (by omega),h _ (by omega)]

theorem beat (h : Before x a n v) (b : Has x a 27 g) (le : t ≤ 12) :
    Before (run x t) (a+t) n (scan (signals g t) v) := by
  induction t with
  | zero => simpa [run,signals,scan] using h
  | succ t ih =>
    rw [signals,scan_append,run,show a+↑(t+1)=a+↑t+1 by omega]
    exact next (ih (by omega)) (b.after t (by omega))

theorem along (h : Before x a n v) (b : Scheduled x a t) :
    Before (run x (12*t)) (Countdown.edge a t) n (scan (stream t) v) := by
  induction t with
  | zero => simpa [Countdown.edge,run,stream,scan] using h
  | succ k ih =>
    rw [stream,scan_append,
      show Countdown.edge a (k+1)=Countdown.edge a k+↑(12:Nat) by unfold Countdown.edge;omega,
      Nat.mul_succ,run_add]
    exact beat (ih (fun i hi => b i (by omega))) (b k (by omega)) (by decide)

def read (x : Row) (a : Int) (n : Nat) :=
  clock.decode observe (fun i => x (a-1-i)) n


theorem recover (m k : Nat) (h : Before x a (width n) (clock.state m))
    (b : Scheduled x a (32*k+3)) :
    read (run x (tick k)) (a+↑(tick k)) n = (m+k)%2^n := by
  have z := along h b
  have advance : scan (stream (32*k)) (clock.state m) = clock.state (m+k) := by
    unfold Odometer.Clock.state
    rw [iterate_add]
    simp only [clock]
    exact (steps k (iterate (scan (stream 32)) m Odometer.blank)).symm
  rw [stream_add,scan_append,advance] at z
  rw [show tick k = 12*(32*k+3) by unfold tick;omega]
  apply clock.read (packet _) _ _ (m+k)
  intro i hi
  unfold Odometer.Clock.sample
  exact z (clock.tap i) (contains i n hi)

/-- Align the nominal start with the register period, using length only.
The extra cost is fewer than one full register cycle. -/
def start (n len : Nat) := 2^n*((18*len)/2^n+1)
def extra (n len : Nat) := start n len - ZeroTest.base len

theorem alignment (n len : Nat) :
    ZeroTest.base len + extra n len = start n len ∧ extra n len < 2^n := by
  have q := Nat.mod_add_div (18*len) (2^n)
  have r := Nat.mod_lt (18*len) (show 0 < 2^n from Nat.pow_pos (by decide))
  unfold extra ZeroTest.base start
  rw [Nat.mul_succ]
  omega

def layout (n : Nat) (u : List Op) :=
  ZeroTest.layout u 32 (14+32*extra n u.length)

def operand (n m : Nat) (i : Int) :=
  if i < -(↑(width n):Int) then false else clock.state m (-1-i).toNat

def encode (n m : Nat) (u : List Op) :=
  encoded 0 (operand n m) 1 (layout n u)

theorem finite (n m : Nat) (u : List Op) :
    (∀ i < -(↑(width n):Int), encode n m u i = false) ∧
    ∀ i ≥ 83+(↑(cells (layout n u)):Int), encode n m u i = false := by
  obtain ⟨lo,hi⟩ := exterior 0 (operand n m) 1 (layout n u)
  constructor
  · intro i lt
    rw [encode,lo _ (by omega),operand,if_pos lt]
  simpa [encode] using hi

theorem seed (n m : Nat) (u : List Op) :
    Before (encode n m u) 0 (width n) (clock.state m) := by
  intro i hi
  rw [encode,(exterior _ _ _ _).1 _ (by omega),operand,if_neg (by omega),
    show ((-1:Int)-(0-1-↑i)).toNat = i by omega]

variable {u : List Op} {len : Nat} {h : Int}

theorem timing (e : Square.Effect u 1 1 len h) (n : Nat) :
    Square.finish (layout n u) 1 = 2 ∧
    (beats (layout n u) 1 : Int) = 32*(↑(start n len)+h) := by
  unfold layout
  rw [e.length]
  obtain ⟨f,_,d⟩ := ZeroTest.layout_ok e 32 (14+32*extra n len)
  have eq := (alignment n len).1
  unfold ZeroTest.base at eq
  refine ⟨f,?_⟩
  omega

/-- For every poll until the collision, the register reads m+k modulo
2^n, and a standard weighted trit says whether more units remain. -/
theorem transfer (e : Square.Effect u 1 1 len h) (n m k : Nat) (hk : ↑k ≤ h) :
    let t := tick (start n len+k)
    let y := run (encode n m u) t
    Has y (↑t) 16 (trit.state (if ↑k = h then 0 else 1)) ∧
    read y (↑t) n = (m+k)%2^n := by
  obtain ⟨f,d⟩ := timing e n
  have endAt : beats (layout n u) 1 = 32*(start n len+h.toNat) := by omega
  have row : Loaded (encode n m u) 0 1 (layout n u) := init 0 _ _ _
  have p := row.poll f _ endAt (start n len+k) (by omega)
  have s : Scheduled (encode n m u) 0 (32*(start n len+k)+3) :=
    fun i hi => row.extended f _ endAt i (by omega)
  have q := recover m (start n len+k) (seed n m u) s
  rw [Int.zero_add,show (if start n len+k < start n len+h.toNat then (1:Q) else 0) =
    (if ↑k = h then 0 else 1) by split <;> split <;> first | rfl | omega] at p
  rw [Int.zero_add,show m+(start n len+k)=m+k+start n len by omega] at q
  have reduce : (m+k+start n len)%2^n = (m+k)%2^n := by
    unfold start
    rw [Nat.add_mul_mod_self_left]
  exact ⟨p,q.trans reduce⟩

/-- A signed word can transfer its full nonnegative value to any
independent starting phase. With sufficient precision there is no wrap. -/
theorem add (w : List Balance.Sign) (ok : 0 ≤ Balance.height w)
    (n m : Nat) (fits : m+(Balance.height w).toNat < 2^n) :
    let t := tick (start n (2*w.length)+(Balance.height w).toNat)
    let y := run (encode n m (Balance.pass w)) t
    Has y (↑t) 16 (trit.state 0) ∧ read y (↑t) n = m+(Balance.height w).toNat := by
  have e : Square.Effect (Balance.pass w) 1 1 (2*w.length) (Balance.height w) :=
    Square.pass_effect w 1
  have z := transfer e n m (Balance.height w).toNat (by omega)
  simpa [Int.toNat_of_nonneg ok,Nat.mod_eq_of_lt fits] using z

end Rule30.Accumulator
