import Rule30.TransitFrontRegister
import Rule30.TransitLinkPulse

/-!
For consecutive sufficiently high carry rays, launches occur every
P = p*2^i ticks. At launch q the source bit alternates, the target
complements after two launches, and the strip strictly to the right
of the target has just two possible values.
-/
namespace Rule30.Transit.Link
open Ruler (frame)
open Front (Rays)

structure Level (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) : Prop where
  rays : Rays x p r
  blank : ∀ j : Int, j≤r i+1 → x j=false

def period (p i : Nat) := p*2^i
def time (p i q : Nat) := period p i*q
def launch (x : Row) (p i q : Nat) := frame x (time p i q)
def source (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) := launch x p i q (r i)
def target (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) := launch x p i q (r (i+1))
def bias (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) :=
  frame x (period p i) (r (i+1))

variable {x : Row} {p i q : Nat} {r : Nat → Int} {a : Int}

theorem period.next (p i : Nat) : period p (i+1)=period p i*2 := by
  rw [period,period,Nat.pow_succ,Nat.mul_assoc]

theorem time.next (p i q : Nat) : time p i (q+1)=time p i q+period p i := by
  rw [time,time,Nat.mul_succ]

theorem time.raise (p i q : Nat) : time p (i+1) q=time p i (2*q) := by
  rw [time,time,period.next,Nat.mul_assoc]

theorem launch.zero (x : Row) (p i : Nat) : launch x p i 0=x := by
  rw [launch,time,Nat.mul_zero,Ruler.origin]

theorem launch.next (x : Row) (p i q : Nat) :
    launch x p i (q+1)=frame (launch x p i q) (period p i) := by
  rw [launch,launch,time.next,Ruler.add]

theorem Level.at_edge (h : Rays x p r) (e : Center.Edge x a) (low : r i+1<a) :
    Level x p r i :=
  ⟨h,fun _ l => e.2 _ (by omega)⟩

theorem Level.high (h : Rays x p r) (e : Center.Edge x a)
    (lo : r 0+1<a+↑i) : Level x p r i :=
  Level.at_edge h e (by have := h.upper i;omega)

theorem Level.next (h : Level x p r i) : Level x p r (i+1) :=
  ⟨h.rays,fun _ l => h.blank _ (by have := h.rays.lower i;omega)⟩

theorem Level.even (h : Level x p r i) (q : Nat) (j : Int) (hi : r (i+1)<j) :
    launch x p i (2*q) j=x j := by
  have u := h.rays.right (i+1) 0 q hi
  rw [Nat.zero_add,Ruler.origin] at u
  rw [launch,← time.raise]
  exact u

theorem Level.odd (h : Level x p r i) (q : Nat) (j : Int) (hi : r (i+1)<j) :
    launch x p i (2*q+1) j=frame x (period p i) j := by
  rw [launch.next]
  exact Ruler.same (a:=j) (fun k l => h.even _ _ (by omega)) _ _ (by omega)

theorem Level.start (h : Level x p r i) : source x p r i 0=false ∧ target x p r i 0=false := by
  have := h.rays.lower i
  rw [source,target,launch.zero]
  exact ⟨h.blank _ (by omega),h.blank _ (by omega)⟩

theorem Level.alternate (h : Level x p r i) (q : Nat) :
    source x p r i (q+1)= !source x p r i q := by
  rw [source,source,launch,launch,time.next]
  exact h.rays.flip i _

theorem Level.off (h : Level x p r i) (q : Nat) : source x p r i (2*q)=false := by
  rw [source,h.even _ _ (h.rays.lower _),h.blank _ (by omega)]

theorem Level.on (h : Level x p r i) (q : Nat) : source x p r i (2*q+1)=true := by
  rw [h.alternate,h.off];rfl

theorem Level.phase (h : Level x p r i) (q : Nat) : source x p r i q=decide (q%2=1) := by
  rcases show q=2*(q/2) ∨ q=2*(q/2)+1 by omega with e|e
  · rw [e,h.off];simp
  rw [e,h.on];simp

theorem Level.toggle (h : Level x p r i) (q : Nat) :
    target x p r i (q+2)= !target x p r i q := by
  have u := h.rays.flip (i+1) (time p i q)
  rw [show p*2^(i+1)=period p i*2 from period.next ..] at u
  rw [target,target,launch,launch,time.next,time.next]
  rwa [Nat.mul_two,← Nat.add_assoc] at u

theorem Level.turn (h : Level x p r i) (q : Nat) :
    target x p r i (q+1)=
      (target x p r i q ^^ source x p r i q ^^ bias x p r i) := by
  induction q with
  | zero =>
    rw [h.start.1,h.start.2,target,launch,time,Nat.mul_one]
    simp [bias]
  | succ q ih =>
    rw [h.toggle,h.alternate,ih]
    exact (show ∀ a b c : Bool, (!a)=(a ^^ b ^^ c ^^ (!b) ^^ c) by decide) _ _ _

end Rule30.Transit.Link
