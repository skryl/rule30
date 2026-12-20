import Rule30.HiddenFollowPhaseCold
import Rule30.TagRelaySixteenMatrix

/-!
Check a command starting from any admissible eastern continuation.
The packed certificate follows every possible six-bit suffix of a
known prefix. A separate check guards the waiting sections to the west.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile
open Ruler (frame)
open TagRelay.Sixteen
open Plan.Packed (update join)
open Packet (Has evolve)

def clear : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, p, a => decide (eff a=pair p) && clear n (p+1) (update 1 a)

def seed (s : State) (b : Bool) := join 1 (span b) (body b s.phase) s.code

def accepts (s : State) (b : Bool) (proof : Nat) : Bool :=
  let e := s.next b
  clear (s.cost b) (s.phase+13) (seed s b) &&
    Ending.check e.width e.code (s.cost b) (span b+s.width) (seed s b)
      0xffffffffffffffff proof

variable {x : Row} {j : Int} {a p t n : Nat} {s : State} {b : Bool}

theorem cleared (h : clear n p a=true) (l : t<n) :
    eff (evolve a t)=pair (p+t) := by
  induction n generalizing a p t with
  | zero => omega
  | succ n ih =>
    rw [clear,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [evolve,show p+(t+1)=p+1+t by omega]
      exact ih h.2 (by omega)

private def shift (x : Row) (j : Int) : Row := fun i => x (j+i)

private theorem shifted (t : Nat) (i : Int) :
    frame (shift x j) t i=frame x t (j+i) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin];rfl
  | succ t ih => rw [advance,advance,ih,ih,ih,Int.add_assoc,Int.add_assoc]

theorem route (h : s.On x j) (q : Strip x (j-↑(span b)) (span b) (body b s.phase))
    (ok : accepts s b a=true) :
    (s.next b).On (frame x (s.cost b)) (j-↑(span b)) ∧
    ∀ t<s.cost b, Border (frame x t) (j-↑(span b)) (s.phase+13+t) := by
  let m := j-↑(span b)
  have r : Has (shift x m) 0 (span b) (body b s.phase) := by
    intro i l
    rw [shift,Int.zero_add]
    exact (q i l).symm
  have u : Has (shift x m) (0+↑(span b)) s.width s.code := by
    intro i l
    rw [shift,show m+(0+↑(span b)+↑i)=j+↑i by unfold m;omega]
    exact (h i l).symm
  rw [accepts,Bool.and_eq_true] at ok
  have z := (Ending.begin (r.append u)).advance ok.2
  constructor
  · intro i l
    have v := z.1 i l
    rw [Int.zero_add,shifted] at v
    exact v.symm
  intro t l
  refine ⟨evolve (seed s b) t,?_,cleared ok.1 l⟩
  intro i v
  have e := z.2 t l i v
  rw [shifted] at e
  exact e

end Rule30.HiddenFollow.Phase
