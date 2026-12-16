import Rule30.PentaMirrorBrakeLane
import Rule30.PentaMirrorSource

/-! The clock component is one unmodified Rule 30 orbit. The
return line, finite local gates and mark are still auxiliary. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


open Toll.Station (Driver machine)
open Toll (plate)

abbrev Board := Row × State

def advance (p : Nat → Panel) (a : Board) : Board :=
  let z := update p a.2 (a.1 (-1))
  (fun i => step a.1 i || (decide (i= -1) && z.west 0),z)

variable {Q : Type} (u : Driver Q)

def joint : Nat → Board
  | 0 => (u.install,initial)
  | t+1 => advance (field u.D u.N) (joint t)

theorem coupling (t : Nat) :
    joint u t=(u.film t,state (field u.D u.N) (feed u.film) t) := by
  induction t with
  | zero => exact Prod.ext u.initialRow.symm rfl
  | succ t ih =>
    rw [joint,ih]
    refine Prod.ext ?_ rfl
    funext i
    change (step (u.film t) i || (decide (i= -1) &&
      (state (field u.D u.N) (feed u.film) (t+1)).west 0))=_
    rw [follows (good u),attach]
    dsimp only
    rw [volts]
    exact (u.rule t i).symm

theorem pureClock (t : Nat) : (joint u t).2.ring=run seed t := by
  rw [coupling,follows (good u)]
  rfl

def board (q : Two.CM.Table) (σ : Two.CM.State) (t : Nat) :=
  (joint (machine q σ) t).1

theorem sameBoard (q : Two.CM.Table) (σ : Two.CM.State) :
    board q σ=Mirror.board q σ := by
  funext t
  rw [Mirror.agrees,board,coupling]

theorem universal (q : Two.CM.Table) (σ : Two.CM.State) :
    (∃t,plate.fires (board q σ t)) ↔ Two.CM.Terminates q σ := by
  rw [sameBoard,Mirror.universal]

theorem recurring (q : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃t,n≤t ∧ Toll.sparse (board q σ) t) ↔ Two.CM.Terminates q σ := by
  rw [sameBoard,Mirror.recurring]

end Rule30.Penta.Mirror.Brake
