import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryLayout

/-!
A generated score bit controls a full pulse on the literal-input board.
The exposure is repeated after the stationary first report. A separate
one-cell intervention checks the causal dependence at every contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Input
variable {α : Type} {v w : Nat → Row}

/-- Account for the two-tick shift which makes the input sites literal copies. -/
def Shift (v w : Nat → Row) := ∀ t z, v t z=w (2+t) (z+2)

private theorem translate {x y : Row} (h : ∀z,x z=y (z+2)) (t : Nat) (z : Int) :
    Rule30.run x t z=Rule30.run y t (z+2) := by
  induction t generalizing z with
  | zero => exact h z
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem shift (x : Tape) :
    Shift (Rule30.run (RingScan.row (steps x 2))) (Rule30.run (RingScan.row x)) := by
  intro t z
  rw [Rule30.run_add]
  apply translate
  intro i
  by_cases h : i>0
  · rw [RingScan.blank _ i h]
    have e := Cascade.ahead _ 0 (RingScan.blank x) 2 (-i) (by omega)
    rw [Cascade.frame,show (0:Int)+↑(2:Nat)- -i=i+2 by omega] at e
    exact e.symm
  rw [RingScan.row,if_neg h,show i+2=↑(2:Nat)-↑((-i).toNat) by omega,sample]

theorem Shift.edit (h : Shift v w) (t : Nat) (z : Int) (b : Bool) :
    Shift (changed v t z b) (changed w (2+t) (z+2) b) := by
  intro s i
  by_cases l : s<t
  · simp only [changed,if_pos l,if_pos (show 2+s<2+t by omega)]
    exact h s i
  simp only [changed,if_neg l,if_neg (show ¬2+s<2+t by omega),Nat.add_sub_add_left]
  apply translate
  intro p
  simp only [setBit,h t p,show p+2=z+2 ↔ p=z by omega]

theorem Shift.pulse (h : Shift v w) (t : Nat) (z : Int) :
    Pulse v t z ↔ Pulse w (2+t) (z+2) := by
  unfold Pulse symbol
  unfold Shift at h
  simp only [h,←Nat.add_assoc,show ∀d : Nat,z-12+↑d+2=z+2-12+↑d by intro;omega,
    show ∀d : Nat,z-12+↑d+1+2=z+2-12+↑d+1 by intro;omega]

def contact (a : α → Bool) (u : Tally.Program α) (j : Nat) :=
  useTick (amount a u) j-2

def tap (a : α → Bool) (u : Tally.Program α) (j : Nat) :=
  site (wall u) (amount a u) j-2

theorem schedule (a : α → Bool) (u : Tally.Program α) (j : Nat) :
    let T := contact a u j
    date a u+30≤T ∧ T≤date a u+309+336*j ∧
    contact a u (j+1)=T+336 ∧ tap a u (j+1)=tap a u j-144 := by
  have e := after (amount a u) j
  have d := Slots.bound (amount a u)
  dsimp only [contact,date,tap,site]
  unfold useTick visit at *
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem phase (a : α → Bool) (u : Tally.Program α) (j : Nat) :
    2+contact a u j=useTick (amount a u) j := by
  unfold contact useTick visit
  omega

theorem force (a : α → Bool) (u : Tally.Program α) (j : Nat) (b : Bool) :
    let v := Rule30.run (board a u)
    let T := contact a u j
    let z := tap a u j
    Pulse (changed v (T+9) z b) T z ↔ b=true := by
  dsimp only [board,tap]
  rw [((shift (seed a u)).edit _ _ _).pulse,←Nat.add_assoc,phase,Int.sub_add_cancel]
  exact controlled (guard u) (raw a u) j b

/-- No write is made on the actual orbit. Setting the one specified cell
to its opposite in a second experiment reverses the pulse test. -/
theorem acts (a : α → Bool) (u : Tally.Program α) (j : Nat) :
    let v := Rule30.run (board a u)
    let T := contact a u j
    let z := tap a u j
    v (T+9) z=parity (Tally.total a u/6) ∧
    (Pulse v T z ↔ parity (Tally.total a u/6)=true) ∧
    (Pulse (changed v (T+9) z (!v (T+9) z)) T z ↔ ¬Pulse v T z) := by
  dsimp only [board,tap]
  have s := shift (seed a u)
  rw [(s.edit _ _ _).pulse,s.pulse,s _ _,←Nat.add_assoc,phase,Int.sub_add_cancel,
    ←(align a u).2.2]
  exact SixPulse.acts (guard u) (raw a u) j

end Input

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
