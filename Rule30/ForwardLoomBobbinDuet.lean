import Rule30.ForwardLoomBobbinScaleShort

/-! A second register can sit inside a finite control. During a fixed
route it receives phase four on every sweep. Each of its highs is
rewritten in place among the other high residues. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open Action (act below rep)
open Scale (Front arrival)
open Scale.Short (Maps)

structure Control where
  left : Tape
  right : Tape
deriving Repr

def units (m : Nat) := rep [1] m
def slot (c : Control) (m : Nat) := c.left++units m++c.right
def lineUp (c : Control) (m n : Nat) : State := ⟨4,slot c m++units n⟩
def loadPair (c : Control) (x y : Nat) := lineUp c (Scale.size x) (Scale.size y)

def route : Tape → Tape → Tape → Tape
  | p::i,q::j,w => Exact.key p ⟨q,route i j w⟩
  | _,_,w => w

theorem linked {i j : Tape} (a : i.length=j.length) (w : Tape) :
    Maps i j (route i j w) w := by
  induction i generalizing j with
  | nil =>
    rw [show j=[] from List.eq_nil_of_length_eq_zero a.symm]
    exact ⟨rfl,rfl⟩
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons q j =>
      obtain ⟨b,d⟩ := ih (Nat.succ.inj a)
      rw [Maps,route,act,below,Exact.unlock]
      exact ⟨congrArg (List.cons q) b,d⟩

def parked (s : Tape) := List.replicate s.length (4 : Digit)
def hold (p : Digit) (s : Tape) (c : Control) : Control :=
  ⟨route (arrival p s) (parked s) c.left,route (parked s) s c.right⟩

theorem stable (m k : Nat) :
    Maps (List.replicate k 4) (List.replicate k 4) (units m) (units m) := by
  apply Scale.copies (v:=[1])
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ,act,below,show send 4 [1]=⟨4,[1]⟩ by rfl]
    exact ⟨congrArg (List.cons 4) ih.1,ih.2⟩

theorem arrivals (p : Digit) (s : Tape) : (arrival p s).length=s.length := by
  induction s generalizing p with
  | nil => rfl
  | cons q s ih => rw [arrival,List.length_cons,List.length_cons,ih]

theorem routed (p : Digit) (s : Tape) (c : Control) (m : Nat) :
    Front p (slot (hold p s c) m) s (slot c m) := by
  have e : (parked s).length=s.length := List.length_replicate
  have a := linked ((arrivals p s).trans e.symm) c.left
  have b := linked e c.right
  have f := (a.join (stable m _)).join b
  exact ⟨f.1,f.2⟩

def startPhase : Tape := [3,4]
def expand (c : Control) := hold 4 startPhase c

theorem first (c : Control) (m n : Nat) :
    turns (lineUp (expand c) m n) 2=Scale.start (slot c m) n := by
  have g : act [1] startPhase=startPhase ∧ below [1] startPhase=[4] :=
    ⟨rfl,rfl⟩
  have d := Scale.copies g n
  rw [lineUp,expand,units,show 2=startPhase.length by rfl,(routed ..).run d.1,d.2]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
