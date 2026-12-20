import Rule30.DoubleRelayBobbinTrackTwinLaw

/-!
Three arbitrary successive two-counter instructions. Call the axis
of instruction one X and the other axis Y. After X has been read,
a bit remembers the first decision. Two further bits suffice while
reading Y in binary. Their meaning depends on the second instruction.
The stopped instruction is absorbing, including at the start.
-/
namespace Rule30.LampStop.Octave.Three
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)

variable {Q : Type} (p : Program Q)

structure View (Q : Type) where
  pc : Q
  x : Nat
  y : Nat

def look (d : Bool) (s : Two.Config Q) : View Q :=
  ⟨s.pc,Twin.value s d,Twin.value s (!d)⟩
def same (d : Bool) (q : Q) := decide (Twin.axis (p q)=d)
def dest (q : Q) (b : Bool) := Twin.dest q b (p q)
def down (q : Q) := decide (Twin.mode (p q)=.prefix)
def update (q : Q) (x : Nat) : Nat :=
  match p q with
  | .incX _ | .incY _ => x+1
  | .decX _ _ | .decY _ _ => x-1
  | .halt => x

def step (d : Bool) (s : View Q) : View Q :=
  if same p d s.pc then
    ⟨dest p s.pc (decide (s.x=0)),update p s.pc s.x,s.y⟩
  else
    ⟨dest p s.pc (decide (s.y=0)),s.x,update p s.pc s.y⟩

theorem project (d : Bool) (s : Two.Config Q) :
    look d (Two.step p s)=step p d (look d s) := by
  cases h : p s.pc <;> cases d <;>
    simp [look,step,same,dest,update,Two.step,h,Twin.value,Twin.axis,Twin.dest]
  all_goals split <;> simp_all

abbrev Pair := Bool × Bool
abbrev Reg := Bool × Pair
def extend (x : Nat) (b : Bool) := 2*x+b.toNat

/-- If instruction two reads X, keep its test and the provisional
third test. If it reads Y, hold the test of X in reserve as long
as Y is still zero. Once Y is nonzero it stays nonzero. -/
def residue (d : Bool) (q : Q) (x y : Nat) : Pair :=
  if same p d q then
    let a := decide (x=0)
    (a,if same p d (dest p q a) then decide (update p q x=0) else decide (y=0))
  else
    (decide (y=0),if decide (y=0) || same p d (dest p q false) then decide (x=0)
      else decide (update p q y=0))

def feed (d : Bool) (q : Q) (b : Bool) (r : Pair) : Pair :=
  if same p d q then
    (r.1,r.2 && (same p d (dest p q r.1) || !b))
  else if r.1 && !b then r
  else (false,if same p d (dest p q false) then r.2 else r.1 && b && down p q)

def exit (d : Bool) (q : Q) (r : Pair) : Q :=
  let n := dest p q r.1
  dest p n (if same p d q || !r.1 || same p d n then r.2 else decide (update p q 0=0))

private theorem zero (x : Nat) (b : Bool) :
    decide (extend x b=0)=(decide (x=0) && !b) := by
  cases b <;> simp [extend] <;> omega

private theorem bit (q : Q) (y : Nat) (b : Bool) (l : (decide (y=0) && !b)=false) :
    decide (update p q (extend y b)=0)=(decide (y=0) && b && down p q) := by
  cases h : p q <;> cases b <;>
    simp [update,h,extend,down,Twin.mode] at * <;> omega

theorem feed_ok (d : Bool) (q : Q) (x y : Nat) (b : Bool) :
    feed p d q b (residue p d q x y)=residue p d q x (extend y b) := by
  cases h : same p d q
  · by_cases t : (decide (y=0) && !b)=true
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
      rw [decide_eq_true_eq] at u
      subst y
      cases b <;> first | contradiction | simp [feed,h,residue,extend]
    have a : (decide (y=0) && !b)=false := Bool.eq_false_iff.mpr t
    cases r : same p d (dest p q false) <;>
      simp [feed,h,residue,r,zero,a,bit p q y b a]
  cases r : same p d (dest p q (decide (x=0))) <;>
    simp [feed,h,residue,r,zero]

theorem exit_ok (d : Bool) (q : Q) (x y : Nat) :
    exit p d q (residue p d q x y)=(step p d (step p d ⟨q,x,y⟩)).pc := by
  cases h : same p d q
  · by_cases r : y=0
    · subst y
      cases a : same p d (dest p q true) <;> simp [step,exit,residue,h,a]
    cases a : same p d (dest p q false) <;> simp [step,exit,residue,h,a,r]
  cases a : same p d (dest p q (decide (x=0))) <;> simp [step,exit,residue,h,a]

def register (q : Q) (x y : Nat) : Reg :=
  let b := decide (x=0)
  (b,residue p (Twin.axis (p q)) (dest p q b) (update p q x) y)

def receive (q : Q) (b : Bool) (r : Reg) : Reg :=
  (r.1,feed p (Twin.axis (p q)) (dest p q r.1) b r.2)

def output (q : Q) (r : Reg) := exit p (Twin.axis (p q)) (dest p q r.1) r.2

theorem receive_ok (q : Q) (x y : Nat) (b : Bool) :
    receive p q b (register p q x y)=register p q x (extend y b) := by
  simp only [receive,register,feed_ok]

theorem output_ok (s : Two.Config Q) :
    let d := Twin.axis (p s.pc)
    output p s.pc (register p s.pc (Twin.value s d) (Twin.value s (!d)))=
      (Two.step p (Two.step p (Two.step p s))).pc := by
  let d := Twin.axis (p s.pc)
  have a := project p d s
  conv at a => rhs; simp only [look,step,if_pos (show same p d s.pc=true by simp [same,d])]
  have g := project p d (Two.step p (Two.step p s))
  conv at g => rhs; rw [project,a]
  dsimp only [output,register]
  rw [exit_ok]
  exact (congrArg View.pc g).symm

private theorem lower (q : Q) (x : Nat) : x≤update p q x+1 := by
  cases h : p q <;> simp [update,h] <;> omega

private theorem stable (d : Bool) (q : Q) (x z y : Nat) (l : 2≤x) (h : 2≤z) :
    residue p d q x y=residue p d q z y := by
  have a := lower p q x
  have b := lower p q z
  simp [residue,show x≠0 by omega,show z≠0 by omega,
    show update p q x≠0 by omega,show update p q z≠0 by omega]

theorem capped (q : Q) (x y : Nat) :
    register p q (min x 3) y=register p q x y := by
  by_cases h : x≤3
  · rw [Nat.min_eq_left h]
  have a := lower p q x
  have b := lower p q 3
  simp only [Nat.min_eq_right (show 3≤x by omega),register,decide_eq_false (show x≠0 by omega)]
  exact congrArg (Prod.mk false) (stable p _ _ _ _ _ (by omega) (by omega))

end Rule30.LampStop.Octave.Three
