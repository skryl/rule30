import Rule30.GridRevisitMajorityHigherBoard

/-!
Both panels are driven by a weighted total of independent singleton literals. A read is timed from the end of the live quotient. Every ordinary and edited observation below is a raw Rule 30 sample.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Board
open Field.Crystal.Digit

def broad : Layout := ⟨27,Adder.word⟩
def serial : Layout := ⟨31,Ripple.word⟩

def cell (x : Row) (t n : Nat) := Rule30.run x t (↑t-↑n)

def put (x : Row) (t n : Nat) (b : Bool) := Rec.trial x t (↑t-↑n) b

def after (x : Row) (t s n : Nat) := Rule30.run x s (↑(t+s:Nat)-↑n)

theorem add (q : Which) (w : List Nat) (a : Tape) :
    let x := board broad q w a
    let t := base w a q
    let n := origin w q
    let j := count w a%4
    let b := marker w a q
    cell x (t+102) (n+11)=(!b) ∧
    cell x (t+104) (n+13)=Adder.total j b ∧
    cell x (t+108) (n+19)=Adder.total j b ∧
    cell x (t+113) (n+26)=Adder.carry j b ∧
    ∀ v : Bool, let y := put x (t+102) (n+11) (!v)
                after y (t+102) 2 (n+13)=Adder.total j v ∧
                after y (t+102) 6 (n+19)=Adder.total j v ∧
                after y (t+102) 11 (n+26)=Adder.carry j v := by
  obtain ⟨h,g⟩ := launch broad q w a
  have z := Adder.pin (range w q) h g
  have u := Adder.run (range w q) h g
  rw [←steps_add,←Nat.add_assoc] at z
  simp only [←steps_add,←Nat.add_assoc] at u
  refine ⟨tap z,tap u.1,tap u.2.1,tap u.2.2,?_⟩
  intro v
  have r := Adder.trial (range w q) h g v
  rw [←steps_add,←Nat.add_assoc] at r
  exact ⟨edited r.1,edited r.2.1,edited r.2.2⟩

theorem increment (q : Which) (w : List Nat) (a : Tape) :
    let x := board serial q w a
    let t := base w a q
    let n := origin w q
    let j := count w a%8
    let b := marker w a q
    cell x (t+99) (n+5)=(!b) ∧
    cell x (t+109) (n+20)=Ripple.low j b ∧
    cell x (t+110) (n+24)=(!Ripple.carry j b) ∧
    cell x (t+111) (n+26)=Ripple.middle j b ∧
    cell x (t+112) (n+28)=Ripple.carryNext j b ∧
    cell x (t+113) (n+30)=Ripple.high j b ∧
    after (put x (t+112) (n+28) (!Ripple.carryNext j b)) (t+112) 1 (n+30)=(!Ripple.high j b) ∧
    ∀ v : Bool, let y := put x (t+99) (n+5) (!v)
                after y (t+99) 10 (n+20)=Ripple.low j v ∧
                after y (t+99) 11 (n+24)=(!Ripple.carry j v) ∧
                after y (t+99) 12 (n+26)=Ripple.middle j v ∧
                after y (t+99) 13 (n+28)=Ripple.carryNext j v ∧
                after y (t+99) 14 (n+30)=Ripple.high j v := by
  obtain ⟨h,g⟩ := launch serial q w a
  have z := Ripple.pin (range w q) h g
  have u := Ripple.run (range w q) h g
  rw [←steps_add,←Nat.add_assoc] at z
  simp only [Ripple.Outputs,←steps_add,←Nat.add_assoc] at u
  refine ⟨tap z,tap u.1,tap u.2.1,tap u.2.2.1,tap u.2.2.2.1,tap u.2.2.2.2.1,
    edited (s:=1) u.2.2.2.2.2,?_⟩
  intro v
  have r := Ripple.trial (range w q) h g v
  rw [←steps_add,←Nat.add_assoc] at r
  exact ⟨edited r.1,edited r.2.1,edited r.2.2.1,edited r.2.2.2.1,edited r.2.2.2.2.1⟩

end Higher.Board

end Rule30.Grid.Revisit.Majority
