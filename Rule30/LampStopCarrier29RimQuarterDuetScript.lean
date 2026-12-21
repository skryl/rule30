import Rule30.LampStopCarrier29RimQuarterDuetCycle

/-! Physical arithmetic after the marker. Each operation uses the raw three bits at its own entrance. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

structure Op where
  span : Nat
  rev : Bool
  bias : Nat
  gain : Nat
  toggle : Bool
deriving DecidableEq, Repr

def Op.act (o : Op) (s : State) := s.step o.rev o.bias o.gain o.toggle

def clock (b e : Bool) (t : Nat) := evolve 136 ((marker b e).take t)
def tail (b e : Bool) (t : Nat) := (marker b e).drop t

def Check (b e : Bool) (t : Nat) (o : Op) : Prop :=
  o.span≤(tail b e t).length ∧ ∀h : Bool,∀p : Fin 4,
    evolve (word (clock b e t) ⟨h,p⟩) ((tail b e t).take o.span)=
      word (clock b e (t+o.span)) (o.act ⟨h,p⟩)

instance (b e : Bool) (t : Nat) (o : Op) : Decidable (Check b e t o) := by
  unfold Check
  infer_instance

def valid (b e : Bool) (t : Nat) : List Op → Bool
  | [] => true
  | o::v => decide (Check b e t o) && valid b e (t+o.span) v

def ticks (t : Nat) : List Op → Nat
  | [] => t
  | o::v => ticks (t+o.span) v

def execute (s : State) : List Op → State
  | [] => s
  | o::v => execute (o.act s) v

structure Ready (x : Row) (n : Nat) (b e : Bool) (t : Nat) (s : State) : Prop where
  data : At x n (clock b e t) s
  source : Shows x n (tail b e t)

variable {x : Row} {n k t : Nat} {b d e : Bool} {s : State}
  {o : Op} {u v : List Op}

theorem beginRun (a : Report x n d k) (h : At (frame x (departure d k)) n 136 s) :
    Ready (frame x (departure d k)) n (odd k) (lowBit d k) 0 s := by
  exact ⟨h,by simpa [tail] using a.fresh⟩

theorem Ready.bits (h : Ready x n b e t s) : read x n=s := h.data.reads

theorem Ready.move (h : Ready x n b e t s) (c : Check b e t o) :
    Ready (frame x o.span) n b e (t+o.span) (o.act s) := by
  have f := Data.until h.data h.source c.1
  rw [c.2 s.high s.pair] at f
  refine ⟨f,?_⟩
  rw [tail,←List.drop_drop]
  intro i l
  rw [List.getElem_drop]
  rw [List.length_drop] at l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact h.source (o.span+i) (by unfold tail;omega)

theorem Ready.play (h : Ready x n b e t s) (c : valid b e t v=true) :
    Ready (frame x (ticks 0 v)) n b e (ticks t v) (execute s v) := by
  have add (t a : Nat) (u : List Op) : ticks (t+a) u=t+ticks a u := by
    induction u generalizing a with
    | nil => rfl
    | cons o u ih => rw [ticks,ticks,Nat.add_assoc,ih]
  induction v generalizing x t s with
  | nil => rw [ticks,Ruler.origin,ticks,execute];exact h
  | cons o v ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at c
    rw [ticks,show ticks (0+o.span) v=o.span+ticks 0 v by
      rw [Nat.zero_add,←add,Nat.add_zero],Ruler.add,ticks,execute]
    exact ih (h.move c.1) c.2

theorem split (c : valid b e t (u++v)=true) :
    valid b e t u=true ∧ valid b e (ticks t u) v=true := by
  induction u generalizing t with
  | nil => exact ⟨rfl,c⟩
  | cons o u ih =>
    simp only [List.cons_append,valid,Bool.and_eq_true,ticks] at c ⊢
    exact ⟨⟨c.1,(ih c.2).1⟩,(ih c.2).2⟩

theorem Ready.prefix (h : Ready x n b e t s) (c : valid b e t (u++v)=true) :
    read (frame x (ticks 0 u)) n=execute s u := (h.play (split c).1).bits

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
