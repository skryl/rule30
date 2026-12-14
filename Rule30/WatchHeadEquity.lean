import Rule30.Quad.GliderTallyReply
import Rule30.WatchHeadScalePanel

/-!
Two nonnegative amounts U,V with U ≥ V. During a positive difference
the current station waits and V gains one. At equality a card chooses
a gain of one or two for U and the next station becomes current.
The same rule applies at every step, including the first step after
a gain. In particular, that step now has positive difference.
-/
namespace Rule30.HeadEquity
open Quad.Glider.Tally (Op)
open Quad.Glider.Tally (Program deck tail answer)

abbrev Pair := Bool × Bool
abbrev Tape := Nat → Pair

def program (p : Tape) (i : Nat) : Op := .sense (p i).1 (p i).2
def cards (p : Tape) (r : Nat) := deck (tail (program p) r)
def gain (d : Pair) := 1+(answer d.1 d.2).toNat
def edge (r : Nat) : Int := -38-5048*↑r

structure State where
  u : Nat
  v : Nat
  r : Nat

def start (u v : Nat) : State := ⟨u,v,u⟩

namespace State

def time (s : State) := 3818*s.r+46*s.v
def gap (s : State) := s.u-s.v
def zero (s : State) := decide (s.u=s.v)

def next (s : State) (p : Tape) : State :=
  if s.u=s.v then ⟨s.u+gain (p s.r),s.v,s.r+1⟩ else ⟨s.u,s.v+1,s.r⟩

def cost (s : State) := if s.u=s.v then 3818 else 46

def visit (s : State) (p : Tape) : Nat → State
  | 0 => s
  | i+1 => (visit s p i).next p

def elapsed (s : State) (p : Tape) : Nat → Nat
  | 0 => 0
  | i+1 => elapsed s p i+(s.visit p i).cost

structure Valid (s : State) (u : Nat) : Prop where
  order : s.v≤s.u
  index : u≤s.r
  wait : s.gap≤2 ∨ (s.r=u ∧ s.u=u)

variable {s : State} {u : Nat} (p : Tape)

theorem initial {v : Nat} (h : v≤u) : (start u v).Valid u :=
  ⟨h,Nat.le_refl _,Or.inr ⟨rfl,rfl⟩⟩

theorem clock (s : State) : (s.next p).time=s.time+s.cost := by
  unfold time next cost
  split <;> simp only <;> omega

theorem phase (s : State) : s.time=46*(83*s.r+s.v) := by unfold time;omega

theorem equal (e : s.u=s.v) :
    (s.next p).u=s.u+gain (p s.r) ∧ (s.next p).v=s.v ∧ (s.next p).r=s.r+1 ∧
    (s.next p).gap=gain (p s.r) ∧ (s.next p).zero=false := by
  simp [next,gap,zero,e]
  unfold gain
  omega

theorem Valid.positive (h : s.Valid u) (e : s.u≠s.v) :
    (s.next p).u=s.u ∧ (s.next p).v=s.v+1 ∧ (s.next p).r=s.r ∧
    (s.next p).gap=s.gap-1 ∧ (s.next p).zero=(s.gap==1) := by
  have a := h.order
  simp [next,gap,zero,e]
  refine ⟨by omega,?_⟩
  rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]
  omega

theorem Valid.advance (h : s.Valid u) : (s.next p).Valid u := by
  have a := h.index
  have d := h.order
  by_cases e : s.u=s.v
  · obtain ⟨i,j,k,r,_⟩ := equal p e
    refine ⟨by omega,by omega,Or.inl ?_⟩
    rw [r,gain]
    cases answer (p s.r).1 (p s.r).2 <;> decide
  obtain ⟨i,j,k,r,_⟩ := h.positive p e
  have g := h.wait
  exact ⟨by omega,by omega,by omega⟩

theorem Valid.bound (h : s.Valid u) : s.gap≤u+2 := by
  have a := h.wait
  unfold gap at *
  omega

theorem Valid.indexed (h : s.Valid u) (g : u<s.r) : s.gap≤2 := by
  have a := h.wait
  omega

theorem lower (s : State) (n : Nat) : 46*n≤s.elapsed p n := by
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,cost]
    split <;> omega

end State
end Rule30.HeadEquity
