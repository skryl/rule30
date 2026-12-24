import Rule30.CouplerStripeSelectCodePad

/-! Only the data and spacings enter the tape compiler.
The address is an independent literal cell. Arbitrary nonnegative
codes give arbitrary positive multiples of 64 ticks per stage. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)

abbrev Entry := Nat × Record

def elapsed : List Entry → Nat
  | [] => 0
  | a::xs => delay a.1+elapsed xs

def size (xs : List Entry) : Int := 2*↑(elapsed xs)

def tape : List Entry → Row
  | [] => blanks
  | a::xs => build (tape xs) (size xs) a.2 a.1

def seed (xs : List Entry) (b : Bool) : Row := fun j =>
  if j<0 then false else
  if j<size xs then tape xs j else
  if j=size xs then b else decide (j=size xs+1)

structure Has (x : Row) (xs : List Entry) (b : Bool) : Prop where
  same : ∀j,0≤j → j<size xs → x j=tape xs j
  command : Command x (size xs) b

variable {x y : Row} {i : Int} {a : Entry} {xs : List Entry} {b : Bool}

theorem bound (xs : List Entry) : 0≤size xs := by unfold size;omega

theorem grow (a : Entry) (xs : List Entry) : size (a::xs)=port (size xs) a.1 := by
  unfold size port
  rw [elapsed]
  omega

theorem start (xs : List Entry) (b : Bool) : Has (seed xs b) xs b := by
  have h := bound xs
  constructor
  · intro j l u
    rw [seed,if_neg (by omega),if_pos u]
  constructor
  · rw [seed,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true rfl]

theorem finite (xs : List Entry) (b : Bool) (j : Int)
    (l : j<0 ∨ size xs+1<j) : seed xs b j=false := by
  rw [seed]
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem Has.ready (h : Has x (a::xs) b) :
    Ready x (size xs) a.1 a.2 b := by
  constructor
  · intro k l
    have v := bound xs
    rw [h.same _ (by omega) (by rw [grow];unfold port;omega),tape,cells]
  rw [←grow a xs]
  exact h.command

theorem cone (h : ∀j,0≤j → j<i → x j=y j) (t : Nat) (j : Int)
    (l : 0≤j) (u : j+2*↑t<i) : right x t j=right y t j := by
  induction t generalizing j with
  | zero =>
    rw [Switch.Register.start,Switch.Register.start,h _ l (by omega)]
  | succ t ih =>
    rw [Switch.Register.advance,Switch.Register.advance,ih j l (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem Has.step (h : Has x (a::xs) b) :
    Has (right x (delay a.1)) xs (emit a.2 b) := by
  refine ⟨?_,h.ready.contact.1⟩
  intro j l u
  rw [cone h.same _ _ l (by rw [grow];unfold port;omega),tape,produced,pad,if_pos u]

end Rule30.WriteChain.Select.Code
