import Rule30.Commands
import Rule30.Ruler

/-!
A source on a right-moving half-line, observed by a receiver on its left.
The receiver sees the leading bit and the OR of the leading two bits.
Until that trace changes, the entire receiver evolves identically.
-/
namespace Rule30.Transit.West
open Carrier (ray Agree)
open Commands (Op)
open Ruler (frame)

def pair (x : Row) (d : Int) (t : Nat) : Op := (frame x t d,frame x t (d+1))

def visible (q : Op) : Op := (q.1,q.1 || q.2)

def trace (x : Row) (d : Int) (t : Nat) : Op := visible (pair x d t)

def Common (x y : Row) (d : Int) (n : Nat) : Prop :=
  ∀ t, t<n → trace x d t = trace y d t

/-- A fixed translation of the source's entire right half-line. -/
def Supplies (z : Row) (a : Int) (x : Row) (d : Int) :=
  ∀ i : Int, 0 ≤ i → z (a+i)=x (d+i)

def attach (a : Int) (p x : Row) (d : Int) : Row :=
  fun j => if j<a then p j else x (d+(j-a))

variable {x y z p : Row} {a d c : Int} {t n : Nat}

theorem supplies (a : Int) (p x : Row) (d : Int) : Supplies (attach a p x d) a x d := by
  intro i hi
  simp [attach,show ¬a+i<a by omega,show a+i-a=i by omega]

theorem tick (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i = localRule (frame x t i) (frame x t (i+1)) (frame x t (i+2)) := by
  rw [Ruler.add]
  change localRule (frame x t (i+1-1)) (frame x t (i+1)) (frame x t (i+1+1))=_
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega]

theorem Supplies.after (h : Supplies z a x d) (t : Nat) :
    Supplies (frame z t) a (frame x t) d := by
  induction t with
  | zero => simpa only [Ruler.origin]
  | succ t ih =>
    intro i hi
    rw [tick,tick,ih _ hi,Int.add_assoc a i 1,Int.add_assoc a i 2,
      ih _ (by omega),ih _ (by omega),Int.add_assoc d i 1,Int.add_assoc d i 2]

theorem Supplies.site (h : Supplies z a x d) (t : Nat) (i : Int) (hi : 0 ≤ i) :
    ray z t (a+2*t+i) = frame x t (d+i) := by
  rw [← h.after t i hi,ray,frame,show a+2*t+i-↑t=a+i+↑t by omega]

theorem Supplies.at_pair (h : Supplies z a x d) (t : Nat) :
    (ray z t (a+2*t),ray z t (a+2*t+1)) = pair x d t := by
  have f := h.site t 0 (by decide)
  simp only [Int.add_zero] at f
  exact Prod.ext f (h.site t 1 (by decide))

/-- Match only the two visible bits at the source boundary. Everything
farther right is immaterial to the next receiver row. -/
theorem forward (h : Agree (c-1) x y)
    (same : visible (x c,x (c+1))=visible (y c,y (c+1))) :
    Agree (c+1) (ray x 1) (ray y 1) := by
  obtain ⟨first,both⟩ : x c=y c ∧ (x c || x (c+1))=(y c || y (c+1)) :=
    Prod.mk.inj same
  intro j hj
  rw [Carrier.advance,Carrier.advance]
  simp only [ray,run,Int.ofNat_zero,Int.sub_zero]
  rw [h _ (by omega)]
  by_cases top : j=c+1
  · rw [top,show c+1-1=c by omega,localRule,localRule,both]
  rw [h _ (by omega)]
  by_cases last : j=c
  · rw [last,first]
  rw [h _ (by omega)]

theorem unchanged (u : Common x y d n) (a : Int) (p : Row) :
    Agree (a+2*n-1) (ray (attach a p x d) n) (ray (attach a p y d) n) := by
  induction n with
  | zero =>
    intro j hj
    simp [ray,run,attach,show j<a by omega]
  | succ n ih =>
    rw [Carrier.add,Carrier.add,show a+2*↑(n+1:Nat)-1=a+2*n+1 by omega]
    apply forward (ih (fun t lt => u t (by omega)))
    rw [(supplies a p x d).at_pair,(supplies a p y d).at_pair]
    exact u n (by omega)

end Rule30.Transit.West
