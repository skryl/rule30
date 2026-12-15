import Rule30.DoubleRelayScale

/-!
A quadratic clock for iterated arithmetic. The source takes a forward
copy or doubling, a return at the matching rate with one unit omitted,
and two ordinary transfers of the remaining units. A round on w
takes 4w−2 passes. Summing down to one gives exactly 2w².
-/
namespace Rule30.Two.Loop

def base (w : Nat) := 2*(w*w)
def span (w : Nat) := base w+w
def up (x y : Nat) := x+base (x-y)
def gap (x y : Nat) := max x y-min x y

theorem successor (w : Nat) : base (w+1)=base w+4*w+2 := by
  unfold base
  rw [Nat.mul_succ (w+1) w,Nat.succ_mul w w];omega

theorem mono {i j : Nat} (h : i≤j) : base i≤base j :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

def root : Nat → Nat
  | 0 => 0
  | n+1 => if base (root n+1)≤n+1 then root n+1 else root n

theorem bounds (n : Nat) : base (root n)≤n ∧ n<base (root n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [root]
    split
    · rw [successor (root n+1)];omega
    omega

theorem invert {w n : Nat} (l : base w≤n) (u : n<base (w+1)) : root n=w := by
  obtain ⟨a,b⟩ := bounds n
  by_cases p : root n<w
  · have := mono (show root n+1≤w by omega);omega
  by_cases q : w<root n
  · have := mono (show w+1≤root n by omega);omega
  omega

theorem wide (w : Nat) : root (span w)=w := by
  apply invert <;> unfold span
  · omega
  rw [successor];omega

theorem span_mono {i j : Nat} (h : i≤j) : span i≤span j := Nat.add_le_add (mono h) h

theorem low (x y : Nat) : min (up x y) (up y x)=min x y := by
  have u : base 0=0 := rfl
  unfold up
  by_cases p : x≤y
  · rw [show x-y=0 by omega,u];omega
  rw [show y-x=0 by omega,u];omega

theorem upper (x y : Nat) : max (up x y) (up y x)=min x y+span (gap x y) := by
  have u : base 0=0 := rfl
  unfold up span gap
  by_cases p : x≤y
  · rw [show x-y=0 by omega,u,show max x y-min x y=y-x by omega];omega
  rw [show y-x=0 by omega,u,show max x y-min x y=x-y by omega];omega

theorem inverse (x y : Nat) : min (up x y) (up y x)+root (up x y-up y x)=x := by
  rw [low]
  have u : base 0=0 := rfl
  unfold up
  by_cases p : x≤y
  · rw [show x-y=0 by omega,u,show x+0-(y+base (y-x))=0 by omega,root];omega
  rw [show y-x=0 by omega,u,show x+base (x-y)-(y+0)=span (x-y) by unfold span;omega,wide]
  omega

/-- In collect, cross and home the credit is u+1. In out the
processed amount is u+1. In back one unit has been skipped. -/
inductive Stage
  | pair (x y : Nat)
  | collect (r u : Nat)
  | out (r u : Nat)
  | back (r u : Nat)
  | cross (r u : Nat)
  | home (r u : Nat)
  deriving DecidableEq, Repr

namespace Stage

def Legal (d : Nat) : Stage → Prop
  | .pair x y => gap x y=d
  | .collect r u => r+u+1=d
  | .out r u | .back r u => r+u+1≤d
  | .cross r u | .home r u => r+u+1<d

def left : Stage → Nat
  | .pair x y => max (up x y) (up y x)
  | .collect r u | .home r u => base (r+u+1)+r
  | .out r u => base (r+u)+3*(r+u)+1+r
  | .back r u => base (r+u)+2*(r+u)+r
  | .cross r u => base (r+u+1)+(r+u+1)+r

def next : Stage → Stage
  | .pair (x+1) (y+1) => .pair x y
  | .pair 0 y => .collect (y-1) 0
  | .pair x 0 => .collect (x-1) 0
  | .collect (r+1) u => .collect r (u+1)
  | .collect 0 u => .out u 0
  | .out (r+1) u => .out r (u+1)
  | .out 0 u => .back u 0
  | .back (r+1) u => .back r (u+1)
  | .back 0 u => .cross (u-1) 0
  | .cross (r+1) u => .cross r (u+1)
  | .cross 0 u => .home u 0
  | .home (r+1) u => .home r (u+1)
  | .home 0 u => .out u 0

def paid (d : Nat) (a : Stage) : Ferry.Job := .send a.left (span d-a.left)
def raw (d : Nat) (a : Stage) :=
  match a with
  | .pair x y => Ferry.Job.pair (up x y) (up y x)
  | j => paid d j

def locate (d h : Nat) :=
  let k := root h
  let v := h-base k
  if v<k then
    if k=d then collect v (k-v-1) else home v (k-v-1)
  else if v<2*k then cross (v-k) (2*k-v-1)
  else if v≤3*k then back (v-2*k) (3*k-v)
  else out (v-(3*k+1)) (4*k+1-v)

def decode : Ferry.Job → Stage
  | .pair x y => pair (min x y+root (x-y)) (min y x+root (y-x))
  | .send h p => locate (root (h+p)) h

variable {a : Stage} {d : Nat}

theorem raw_size (d : Nat) (a : Stage) : (a.raw d).left=a.left := by cases a <;> rfl

theorem short (p : Legal d a) (h : ∀ x y, a≠pair x y) : a.left<span d := by
  cases a with
  | pair x y => exact False.elim (h _ _ rfl)
  | collect r u =>
    have l : r+u+1=d := p
    rw [left,l,span];omega
  | out r u =>
    have b := span_mono (show r+u+1≤d from p)
    rw [span,successor] at b;rw [left];omega
  | back r u =>
    have b := span_mono (show r+u+1≤d from p)
    rw [span,successor] at b;rw [left];omega
  | cross r u =>
    have b := span_mono (show r+u+1+1≤d from p)
    rw [span,successor] at b;rw [left];omega
  | home r u =>
    have b := span_mono (show r+u+1+1≤d from p)
    rw [span,successor] at b;rw [left];omega

theorem recover (p : Legal d a) : decode (a.raw d)=a := by
  by_cases u : ∃ x y, a=pair x y
  · obtain ⟨x,y,rfl⟩ := u
    rw [raw,decode,inverse,inverse]
  have q : ∀ x y, a≠pair x y := fun x y e => u ⟨x,y,e⟩
  clear u
  have l := short p q
  have e : a.raw d=Ferry.Job.send a.left (span d-a.left) := by
    cases a <;> first | rfl | exact False.elim (q _ _ rfl)
  rw [e,decode,show a.left+(span d-a.left)=span d by omega,wide,locate]
  cases a with
  | pair => exact False.elim (q _ _ rfl)
  | collect r u =>
    have eq : root (collect r u).left=r+u+1 := by
      apply invert <;> rw [left] <;> first | omega | rw [successor (r+u+1)];omega
    rw [eq,left];rw [if_pos (by omega),if_pos (show r+u+1=d from p)];congr 1 <;> omega
  | home r u =>
    have eq : root (home r u).left=r+u+1 := by
      apply invert <;> rw [left] <;> first | omega | rw [successor (r+u+1)];omega
    rw [eq,left];rw [if_pos (by omega),if_neg (Nat.ne_of_lt p)];congr 1 <;> omega
  | cross r u =>
    have eq : root (cross r u).left=r+u+1 := by
      apply invert <;> rw [left] <;> first | omega | rw [successor (r+u+1)];omega
    rw [eq,left];rw [if_neg (by omega),if_pos (by omega)];congr 1 <;> omega
  | back r u =>
    have eq : root (back r u).left=r+u := by
      apply invert <;> rw [left] <;> first | omega | rw [successor];omega
    rw [eq,left];rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    congr 1 <;> omega
  | out r u =>
    have eq : root (out r u).left=r+u := by
      apply invert <;> rw [left] <;> first | omega | rw [successor];omega
    rw [eq,left];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1 <;> omega

end Stage
end Rule30.Two.Loop
