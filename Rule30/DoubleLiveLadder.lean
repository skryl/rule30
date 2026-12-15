import Rule30.TransitFrontRays
import Rule30.DoubleLiveCycleRelaySim

/-!
A physical zero flag on unboundedly many moving rays. A ray at
level i complements after 2^i strobes. On the deepest rays a
strobe leaves any prescribed finite initial interval unchanged.
Together these properties give arbitrary long, repeatable flat
segments terminated by a literal write to the same ray.
-/
namespace Rule30.Two.Ladder
open Ruler (frame add)
open Transit.Front (Rays)

def P (i : Nat) := 2^i
def beat (x : Row) (k : Nat) := frame x (310*k)

theorem beat_zero (x : Row) : beat x 0=x := by rw [beat,Nat.mul_zero,Ruler.origin]

theorem combine (x : Row) (m n : Nat) : beat x (m+n)=beat (beat x m) n := by
  rw [beat,beat,beat,Nat.mul_add,add]

structure Field (r : Nat → Int) (x : Row) : Prop where
  rays : Rays x 310 r
  still : ∀ m : Nat, ∃ lo, ∀ i≥lo, ∀ k≤m, beat x k (r i)=x (r i)

def Flat (x : Row) (a : Int) (b : Bool) (k : Nat) :=
  (∀ t≤k, beat x t a=b) ∧ beat x (k+1) a=(!b)

def flag (x : Row) (a : Int) := x a ^^ beat x 1 a

def left (x : Row) (a : Int) (i : Nat) :=
  Odometer.first (fun k => flag (beat x k) a) (P i)

variable {x : Row} {r : Nat → Int} {i k m : Nat} {a : Int} {b : Bool}

theorem Field.after (h : Field r x) (u : Nat) : Field r (beat x u) := by
  constructor
  · intro j
    rw [beat,←add]
    exact h.rays.shift j _
  intro m
  obtain ⟨lo,e⟩ := h.still (u+m)
  refine ⟨lo,fun i l k c => ?_⟩
  rw [←combine,e _ l _ (by omega),e _ l _ (by omega)]

theorem Field.toggle (h : Field r x) (i t : Nat) :
    beat x (t+P i) (r i)=(!beat x t (r i)) := by
  rw [beat,beat,Nat.mul_add,P,h.rays.flip]

theorem Flat.raw (h : Flat x a b k) : x a=b := by
  simpa only [beat_zero] using h.1 0 (Nat.zero_le _)

theorem Flat.zero (h : Flat x a b k) :
    flag x a=decide (k=0) ∧ beat x 1 a=(b ^^ decide (k=0)) := by
  rw [flag,h.raw]
  by_cases e : k=0
  · subst k
    rw [h.2]
    cases b <;> decide
  rw [h.1 1 (by omega),decide_eq_false e,Bool.xor_false,Bool.xor_self]
  exact ⟨rfl,rfl⟩

theorem Flat.forward (h : Flat x a b k) (u : Nat) (l : u≤k) :
    Flat (beat x u) a b (k-u) := by
  constructor
  · intro t g
    rw [←combine,h.1 _ (by omega)]
  rw [←combine,show u+(k-u+1)=k+1 by omega,h.2]

theorem Flat.read (h : Flat x a b k) (g : k<P i) : left x a i=k := by
  let f (u : Nat) := flag (beat x u) a
  let j := left x a i
  obtain ⟨u,v,w⟩ := Odometer.first_spec f (P i)
  change j≤P i at u
  have z (t : Nat) (e : t≤k) : f t=decide (t=k) :=
    (h.forward t e).zero.1.trans (decide_eq_decide.mpr (by omega))
  by_cases p : k<j
  · have l : f k=false := v k p
    rw [z _ (by omega),decide_eq_true rfl] at l
    contradiction
  by_cases p' : j=k
  · exact p'
  have a : f j=false := by rw [z _ (by omega),decide_eq_false p']
  have b : j=P i := w a
  omega

theorem Field.complement (h : Field r x) (g : Flat x (r i) b k) :
    Flat (beat x (P i)) (r i) (!b) k := by
  constructor
  · intro t l
    rw [←combine,Nat.add_comm,h.toggle,g.1 t l]
  rw [←combine,Nat.add_comm,h.toggle,g.2]

/-- At a fresh level with a sufficiently long initial run, acquire
a high segment of the specified length ending in a falling edge. -/
theorem Field.acquire (h : Field r x)
    (u : ∀ t≤m, beat x t (r i)=x (r i)) :
    ∃ k, k<2*P i ∧ m<P i ∧ Flat (beat x k) (r i) true m := by
  let a := r i
  let f (t : Nat) := decide (beat x t a≠x a)
  let l := Odometer.first f (P i)
  obtain ⟨v,prior,last⟩ := Odometer.first_spec f (P i)
  change l≤P i at v
  have hit : beat x l a≠x a := by
    intro e
    have z : f l=false := decide_eq_false (by simp [e])
    have q : l=P i := last z
    have p := h.toggle i 0
    rw [Nat.zero_add,beat_zero,←q] at p
    change beat x l a=(!x a) at p
    rw [e] at p
    exact (show ∀ b : Bool, b≠(!b) by decide) _ p
  have lower : m<l := by
    by_cases c : m<l
    · exact c
    exact False.elim (hit (u _ (by omega)))
  let d := l-m-1
  have g : Flat (beat x d) a (x a) m := by
    constructor
    · intro t b
      have p : f (d+t)=false := prior _ (by unfold d;omega)
      rw [←combine]
      exact Classical.byContradiction (of_decide_eq_false p)
    rw [←combine,show d+(m+1)=l by unfold d;omega]
    exact (show ∀ x y : Bool, x≠y → x=(!y) by decide) _ _ hit
  have p : d<P i := by unfold d;omega
  cases e : x a
  · rw [e] at g
    exact ⟨d+P i,by omega,by omega,by rw [combine]; exact (h.after d).complement g⟩
  rw [e] at g
  exact ⟨d,by omega,by omega,g⟩

end Rule30.Two.Ladder
