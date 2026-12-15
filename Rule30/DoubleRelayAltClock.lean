import Rule30.DoubleRelayAltIndex

/-!
One normalization sweep, with separate launches for its debits
and increments. The last increment reverses the direction bit,
so the next DECJZ X receives its unmodified physical X-zero bit.
-/
namespace Rule30.Two.RelayAlt
open Loop (base span up gap root upper inverse successor wide span_mono invert)

inductive Stage
  | pair (x y : Nat)
  | collect (r u : Nat)
  | out (r u : Nat)
  | back (r u : Nat)
  | give (r u : Nat)
  | move (r u : Nat)
  deriving DecidableEq, Repr

namespace Stage

def Legal (d : Nat) : Stage → Prop
  | .pair x y => gap x y=d
  | .collect r u => r+u+1=d
  | .out r u | .back r u => r+u+1≤d
  | .give r u | .move r u => r+u+1<d

def left : Stage → Nat
  | .pair x y => max (up x y) (up y x)
  | .collect r u => base (r+u+1)+r
  | .move r u => base (r+u+1)+2*r
  | .out r u => base (r+u)+3*(r+u)+1+r
  | .back r u => base (r+u)+2*(r+u)+r
  | .give r u => base (r+u+1)+2*r+1

def next : Stage → Stage
  | .pair (x+1) (y+1) => .pair x y
  | .pair 0 y => .collect (y-1) 0
  | .pair x 0 => .collect (x-1) 0
  | .collect (r+1) u => .collect r (u+1)
  | .collect 0 u => .out u 0
  | .out (r+1) u => .out r (u+1)
  | .out 0 u => .back u 0
  | .back (r+1) u => .back r (u+1)
  | .back 0 u => .give (u-1) 0
  | .give r u => .move r u
  | .move (r+1) u => .give r (u+1)
  | .move 0 u => .out u 0

def paid (d : Nat) (a : Stage) : Ferry.Job := .send a.left (span d-a.left)
def raw (d : Nat) (a : Stage) :=
  match a with
  | .pair x y => Ferry.Job.pair (up x y) (up y x)
  | j => paid d j

def locate (d h : Nat) :=
  let k := root h
  let v := h-base k
  if v<2*k then
    if k=d then collect v (k-v-1)
    else if v%2=0 then move (v/2) (k-v/2-1) else give (v/2) (k-v/2-1)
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
  | give r u =>
    have b := span_mono (show r+u+1+1≤d from p)
    rw [span,successor] at b;rw [left];omega
  | move r u =>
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
  | move r u =>
    have eq : root (move r u).left=r+u+1 := by
      apply invert <;> rw [left] <;> first | omega | rw [successor (r+u+1)];omega
    rw [eq,left];rw [if_pos (by omega),if_neg (Nat.ne_of_lt p),if_pos (by omega)]
    congr 1 <;> omega
  | give r u =>
    have eq : root (give r u).left=r+u+1 := by
      apply invert <;> rw [left] <;> first | omega | rw [successor (r+u+1)];omega
    rw [eq,left];rw [if_pos (by omega),if_neg (Nat.ne_of_lt p),if_neg (by omega)]
    congr 1 <;> omega
  | back r u =>
    have eq : root (back r u).left=r+u := by
      apply invert <;> rw [left] <;> first | omega | rw [successor];omega
    rw [eq,left];rw [if_neg (by omega),if_pos (by omega)]
    congr 1 <;> omega
  | out r u =>
    have eq : root (out r u).left=r+u := by
      apply invert <;> rw [left] <;> first | omega | rw [successor];omega
    rw [eq,left];rw [if_neg (by omega),if_neg (by omega)]
    congr 1 <;> omega

end Stage
end Rule30.Two.RelayAlt
