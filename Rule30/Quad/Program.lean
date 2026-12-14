import Rule30.Quad.Commands
import Rule30.CountRail

/-!
Successive four-state packets, arbitrary trit excursions and a timing
contract for each prefix. A finite input uses the ordinary B tiles.
-/
namespace Rule30.Quad
open Packet Channel

def tokens (u : List Op) := u.map token
def cells (u : List Op) := span (tokens u)

def finish (s : Q) : List Op → Q
  | [] => s
  | g::gs => finish (act g s) gs

def beats (s : Q) : List Op → Nat
  | [] => 0
  | g::gs => units g s + beats (act g s) gs

def ticks (s : Q) (u : List Op) := 12 * beats s u

theorem pass (s : Q) (u : List Op) :
    Pass (tokens u) (reg s) (reg (finish s u)) (ticks s u) := by
  induction u generalizing s with
  | nil => exact Pass.nil
  | cons g gs ih =>
    rw [ticks,beats,Nat.mul_add]
    exact (operation g s).comp (ih _)

theorem append (u v : List Op) (s : Q) :
    finish s (u++v) = finish (finish s u) v ∧
    beats s (u++v) = beats s u + beats (finish s u) v ∧
    cells (u++v) = cells u + cells v := by
  refine ⟨?_,?_,by simp [cells,tokens,span_append]⟩
  · induction u generalizing s with
    | nil => rfl
    | cons g gs ih => rw [List.cons_append,finish,ih,finish]
  induction u generalizing s with
  | nil => simp [beats,finish]
  | cons g gs ih => rw [List.cons_append,beats,ih,beats,finish,Nat.add_assoc]

def initial (j : Int) (s : Q) (u : List Op) := Channel.initial j (reg s) (tokens u)

theorem exact_tails (j : Int) (s : Q) (u : List Op) :
    (∀ i < j-↑(cells u), initial j s u i =
      spacer.data.testBit (19-(j-↑(cells u)-1-i).toNat%20)) ∧
    ∀ i ≥ j+22, initial j s u i = false :=
  Channel.tails _ _ _

theorem prefix_run (j : Int) (s : Q) (u v : List Op) :
    Ready (run (initial j s (u++v)) (ticks s u))
      (j+↑(ticks s u)-↑(cells u)) (reg (finish s u)) (tokens v) := by
  apply (pass s u).run
  have h := initialized j (reg s) (tokens (u++v)) 0
  simpa [initial,tokens,List.map_append] using h

theorem physical (j : Int) (s : Q) (u v : List Op) :
    let t := ticks s u
    let i := j+↑t-↑(cells u)
    let y := run (initial j s (u++v)) t
    (!y (i+12)).toNat + 2*(!y (i+16)).toNat = (finish s u).val :=
  Register.raw (prefix_run j s u v).reg

/-- The original register can run any weighted trit packet list before
entering a four-state program, then supply another trit to its caller. -/
theorem handoff (z : Weighted.Q) (v : List Weighted.Op) (u : List Op) :
    let s := act .merge (widen (Square.finish v z))
    Pass ((v.map CountRail.token ++ [token .merge]) ++ tokens u)
      (CountRail.reg z) (CountRail.reg (lower (finish s u)))
      (Square.duration v z + 216 + ticks s u) := by
  let s := act .merge (widen (Square.finish v z))
  have h := ((CountRail.pass z v).comp (enter _)).comp ((pass s u).comp (leave _))
  rw [List.append_nil,Nat.add_zero] at h
  exact h

end Rule30.Quad
