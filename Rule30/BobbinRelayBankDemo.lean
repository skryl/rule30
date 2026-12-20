import Rule30.BobbinRelayBankLive
import Rule30.Packet

/-!
Short four-arrival and two-arrival layouts. These fixed-size instances
have their own spacing and sampling times, checked directly against
Rule 30. They do not use the general sparse clock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Demo
open Packet
set_option Elab.async false

def row (a : Nat) : Row := fun j => if 0 ≤ j then a.testBit j.toNat else false

theorem atCell (a t j : Nat) :
    run (row a) t (↑t+↑j) = (evolve a t).testBit j := by
  have start : Has (row a) 0 (j+1+2*t) a := by
    intro k _
    simp [row]
  simpa using (start.after (m:=j+1) t (by omega) j (by omega)).symm

def command (q : Op) : Nat := q.2.toNat + 6 + 16*q.1.toNat

def short (a b : Op) := command a ||| (command b <<< 13)

theorem pair (a b : Op) :
    let x := row (short a b)
    run x 3 3 = act a false ∧
    run x 15 15 = act a (act b false) ∧
    run x 15 28 = act b false := by
  have test (a b : Op) :
      (evolve (short a b) 3).testBit 0 = act a false ∧
      (evolve (short a b) 15).testBit 0 = act a (act b false) ∧
      (evolve (short a b) 15).testBit 13 = act b false := by
    rcases a with ⟨s,t⟩
    rcases b with ⟨u,v⟩
    decide +revert +kernel
  simpa only [← atCell] using test a b

def arm (b : Bool) := command (false,!b)

def compact (a b c d : Bool) : Nat :=
  arm a ||| (arm b <<< 11) ||| (arm c <<< 27) ||| (arm d <<< 56)

set_option maxHeartbeats 1000000 in
theorem four (a b c d : Bool) :
    let x := row (compact a b c d)
    run x 1 1 = a ∧
    run x 7 7 = (a ^^ b) ∧ run x 7 18 = b ∧
    run x 19 19 = (a ^^ b ^^ c) ∧ run x 19 30 = (b ^^ c) ∧ run x 19 46 = c ∧
    run x 57 57 = (a ^^ b ^^ c ^^ d) ∧ run x 57 68 = (b ^^ c ^^ d) ∧
    run x 57 84 = (c ^^ d) ∧ run x 57 113 = d := by
  have test (a b c d : Bool) :
      let z := compact a b c d
      (evolve z 1).testBit 0 = a ∧
      (evolve z 7).testBit 0 = (a ^^ b) ∧ (evolve z 7).testBit 11 = b ∧
      (evolve z 19).testBit 0 = (a ^^ b ^^ c) ∧
      (evolve z 19).testBit 11 = (b ^^ c) ∧ (evolve z 19).testBit 27 = c ∧
      (evolve z 57).testBit 0 = (a ^^ b ^^ c ^^ d) ∧
      (evolve z 57).testBit 11 = (b ^^ c ^^ d) ∧
      (evolve z 57).testBit 27 = (c ^^ d) ∧ (evolve z 57).testBit 56 = d := by
    decide +revert +kernel
  simpa only [← atCell] using test a b c d

/-- A copy of the run with just the third newly written register toggled
at tick 19. -/
def trial (x : Row) : Row := fun j => (run x 19 j) ^^ decide (j=46)

theorem afterTrial (z i : Nat) :
    run (trial (row z)) 38 (↑(57:Nat)+↑i) =
      (evolve (evolve z 19 ^^^ (1 <<< 27)) 38).testBit i := by
  have base : Has (trial (row z)) 19 (i+1+2*38) (evolve z 19 ^^^ (1 <<< 27)) := by
    intro j _
    rw [trial,show 19+(↑j:Int) = ↑(19:Nat)+↑j by omega,atCell,Nat.testBit_xor,
      Nat.one_shiftLeft,Nat.testBit_two_pow]
    congr 2
    apply propext
    omega
  simpa using (base.after (m:=i+1) 38 (by omega) i (by omega)).symm

set_option maxHeartbeats 1400000 in
/-- A change to a *later* address can alter both earlier register
readings while leaving the final command's new register intact. -/
theorem redirected (a b c d : Bool) :
    let x := trial (row (compact a b c d))
    run x 38 57 = (a ^^ b ^^ c ^^ d ^^ (!b || c || d)) ∧
    run x 38 68 = (b ^^ c ^^ d ^^ (c && !d)) ∧
    run x 38 84 = !(c ^^ d) ∧ run x 38 113 = d := by
  have test (a b c d : Bool) :
      let z := evolve (evolve (compact a b c d) 19 ^^^ (1 <<< 27)) 38
      z.testBit 0 = (a ^^ b ^^ c ^^ d ^^ (!b || c || d)) ∧
      z.testBit 11 = (b ^^ c ^^ d ^^ (c && !d)) ∧
      z.testBit 27 = !(c ^^ d) ∧ z.testBit 56 = d := by
    decide +revert +kernel
  simpa only [← afterTrial] using test a b c d

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Demo
