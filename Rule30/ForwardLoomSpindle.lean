import Rule30.ForwardLoomRetry

/-! Three separately readable slots. Each stationary instruction
takes seven physical returns, regardless of slot values. -/
namespace Rule30.ForwardLoom.Spindle
open HiddenTile.Holly (Phase cost width data)
open HiddenTile.Holly.Home.Nine

structure Slots where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

inductive Action where
  | keep | pair | trio | rotate | mix | toggle | sense
  deriving DecidableEq, Repr

def code (s : Slots) : Phase :=
  [3,0,4,7,2,8,1,5][4*s.a.toNat+2*s.b.toNat+s.c.toNat]!

def change (o : Action) (s : Slots) : Slots :=
  match o with
  | .keep | .sense => s
  | .pair => ⟨s.b,!s.a,s.c⟩
  | .trio => ⟨s.b,s.c,!s.a⟩
  | .rotate => ⟨s.b,s.c,s.a⟩
  | .mix => ⟨s.b,s.c,s.a ^^ s.b⟩
  | .toggle => ⟨s.a,s.b,s.c ^^ (s.a && s.b)⟩

def program : Action → List Nat
  | .keep => [1,8,20,8,2,23,25]
  | .pair => [1,1,4,4,4,0,20]
  | .trio => [1,0,4,25,4,2,3]
  | .rotate => [2,6,0,4,8,6,2]
  | .mix => [0,1,25,1,3,4,4]
  | .toggle => [1,0,0,2,3,1,2]
  | .sense => [5,2,8,8,2,6,2]

def wire (o : Action) : Feed := fun n => Retry.cmd (program o)[n]!
abbrev Schedule := Nat → Action
def feed (f : Schedule) : Feed := fun n => wire (f (n/7)) (n%7)
def eval (f : Schedule) (s : Slots) : Nat → Slots
  | 0 => s
  | k+1 => change (f k) (eval f s k)

def read (x : Row) : Slots := ⟨x 4,x 6,x 7⟩
def At (x : Row) (f : Schedule) (k : Nat) (s : Slots) :=
  Aligned x (feed f) (7*k) (code s)
def board (f : Schedule) (s : Slots) := place (supply (feed f) 0) (code s)

variable {f : Schedule} {s : Slots} {x : Row} {k : Nat}

theorem initial (f : Schedule) (s : Slots) : At (board f s) f 0 s :=
  HiddenTile.Holly.Home.Nine.initial _ _ _

theorem projections (s : Slots) :
    let i := code s
    8≤width i ∧ (data i).testBit 4=s.a ∧ (data i).testBit 6=s.b ∧ (data i).testBit 7=s.c := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem At.read (g : At x f k s) : Spindle.read x=s := by
  obtain ⟨l,h,b,c⟩ := projections s
  have e (j : Nat) (q : j<8) : x ↑j=(data (code s)).testBit j := by
    simpa using (g.word j (by omega)).symm
  unfold Spindle.read
  rw [show x 4=_ from e 4 (by decide),show x 6=_ from e 6 (by decide),
      show x 7=_ from e 7 (by decide),h,b,c]

set_option maxHeartbeats 5000000

theorem action (o : Action) (s : Slots) : state (wire o) 0 (code s) 7=code (change o s) := by
  rcases s with ⟨a,b,c⟩
  cases o <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem block (f : Schedule) (k : Nat) (s : Slots) :
    state (feed f) (7*k) (code s) 7=code (change (f k) s) := by
  have e (n : Nat) (l : n≤7) :
      state (feed f) (7*k) (code s) n=state (wire (f k)) 0 (code s) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),feed,
        show (7*k+n)/7=k by omega,show (7*k+n)%7=n by omega,Nat.zero_add]
  exact (e 7 (by decide)).trans (action _ _)

theorem computed (f : Schedule) (s : Slots) (k : Nat) :
    state (feed f) 0 (code s) (7*k)=code (eval f s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,eval]

theorem At.step (g : At x f k s) :
    At (run x Bobbin.stride) f (k+1) (change (f k) s) := by
  have a := Aligned.after g 7
  rw [block,←Nat.mul_succ] at a
  exact a

theorem At.after (g : At x f 0 s) (k : Nat) :
    At (run x (Bobbin.stride*k)) f k (eval f s k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact g
  | succ k ih => rw [Nat.mul_succ,run_add,eval];exact ih.step

end Rule30.ForwardLoom.Spindle
