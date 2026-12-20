import Rule30.SelectorInput

/-!
Weighted unsigned literals. A single raw input bit can condition
an arbitrary number of increments, even if the incoming pulse
count is unbounded. The constants occupy the repeated slots.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}

def bank : Nat → Tape → Tape
  | 0,s => s
  | m+1,s => Write.slot true (bank m s)

theorem credit (hn : 2≤n) (h : Running x n i (!b)) (p : drop x n=bank m s) :
    Running x (n+152*m) (i+8*m+m*b.toNat) (!b) ∧ drop x (n+152*m)=s := by
  induction m generalizing n i with
  | zero => simpa [bank] using And.intro h p
  | succ m ih =>
    rw [bank] at p
    obtain ⟨u,v⟩ := run_credit hn h p
    rw [show plus true (!b)=b by cases b <;> rfl] at u
    have t := ih (by omega) u v
    rw [Nat.mul_succ,Nat.mul_succ,Nat.succ_mul m b.toNat]
    rwa [show n+(152*m+152)=n+152+152*m by omega,
      show i+(8*m+8)+(m*b.toNat+b.toNat)=i+(8+b.toNat)+8*m+m*b.toNat by omega]

def lane (m : Nat) := 534+152*m
def wait (m : Nat) := 30+8*m

/-- Reset, take a literal, complement the carry. Each following
credit then adds exactly that literal above its fixed cost. -/
def piece (m : Nat) (b : Bool) (s : Tape) :=
  fast true (fast (!b) (fast false (bank m s)))

theorem issue (hn : 2≤n) (h : Running x n i c) (p : drop x n=piece m b s) :
    Running x (n+lane m) (i+wait m+m*b.toNat) (!b) ∧ drop x (n+lane m)=s := by
  unfold piece at p
  obtain ⟨e,p⟩ := run_fast hn h p
  obtain ⟨g,p⟩ := run_fast (by omega) e p
  obtain ⟨f,p⟩ := run_fast (by omega) g p
  rw [show (!(!(!c && !true) && !(!b)) && !false)=(!b) by cases b <;> cases c <;> rfl] at f
  have q := credit (by omega) f p
  rwa [show n+lane m=n+178+178+178+152*m by unfold lane;omega,
       show i+wait m=i+10+10+10+8*m by unfold wait;omega]

def width : List Nat → Nat
  | [] => 232
  | m::w => lane m+width w

def cost : List Nat → Nat
  | [] => 13
  | m::w => wait m+cost w

def total : List Nat → Tape → Nat
  | [],_ => 0
  | m::w,a => m*(a 0).toNat+total w (drop a 1)

def line : List Nat → Tape → Tape → Tape
  | [],_,s => slow false s
  | m::w,a,s => piece m (a 0) (line w (drop a 1) s)

theorem through (hn : 2≤n) (h : Running x n i c) (p : drop x n=line w a s) :
    Running x (n+width w) (i+cost w+total w a) true ∧ drop x (n+width w)=s := by
  induction w generalizing n i c a with
  | nil =>
    rw [line] at p
    have r := run_slow hn h p
    rw [show (c || !false)=true by cases c <;> rfl] at r
    exact r
  | cons m w ih =>
    rw [line] at p
    obtain ⟨f,g⟩ := issue hn h p
    have z := ih (by omega) f g
    rw [width,cost,total,←Nat.add_assoc n]
    rwa [show i+(wait m+cost w)+(m*(a 0).toNat+total w (drop a 1))=
      i+wait m+m*(a 0).toNat+cost w+total w (drop a 1) by omega]

def ray (w : List Nat) := 168+width w
def base (w : List Nat) := 8+cost w
def date (w : List Nat) := 12*base w-8
def seed (w : List Nat) (a s : Tape) :=
  steps (pad (line w a (Repeat.unscan (stack (base w)) s))) 8

theorem port (w : List Nat) (a s : Tape) :
    Running (steps (seed w a s) (date w)) (ray w) (total w a) true ∧
    drop (steps (seed w a s) (date w)) (ray w)=s := by
  obtain ⟨h,p⟩ := init (line w a (Repeat.unscan (stack (base w)) s))
  obtain ⟨u,v⟩ := through (by decide) h p
  have e : Distance _ (ray w) (base w) := u.pulses.split.1
  have t : 8+date w=12*base w := by unfold date base;omega
  rw [seed,←steps_add,t]
  refine ⟨u.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from e,ray,v,Repeat.packed]

end Rule30.Selector.Weighted
