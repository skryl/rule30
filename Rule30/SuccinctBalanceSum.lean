import Rule30.SuccinctBalanceContact
import Rule30.SuccinctBalanceDoubleEnd

/-! No observation schedule is needed for a two-bit sum. All three
receivers are fixed before the address or the data are specified.
The first to see the common twelve-site mark is unique. The physical
event exists even if no reader observes it. This gives one race per
record, at different spatial locations, with no halt convention for
the controller and no guarantee about marks after a race ends. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run

def wins (x : Row) (j m r : Nat) :=
  m≤2 ∧ sensor (run x r) j (29*m) ∧
    ∀q<r,∀u≤2,¬sensor (run x q) j (29*u)

theorem race (v : Plan) (w : List Bool) (b : Bool) (j m r : Nat) :
    wins (row v w b) j m r ↔ b=true ∧
      m=(v (count w+j)).1.toNat+(v (count w+j)).2.toNat ∧
      r=whenZero w+21618*j+10780+29*m := by
  cases b with
  | false =>
    constructor
    · rintro ⟨a,h,_⟩
      exact False.elim (absent v w j r (by omega) h)
    simp
  | true =>
    let i := count w+j
    let k := (v i).1.toNat+(v i).2.toNat
    have l : k≤2 := by unfold k;cases (v i).1 <;> cases (v i).2 <;> decide
    have h := onset v w
    have z : sensor (run (row v w true) (whenZero w+21618*j+10780+29*k)) j (29*k) :=
      (delayed h j).1
    change _ ↔ true=true ∧ m=k ∧ _
    constructor
    · rintro ⟨a,p,q⟩
      have f : r≤whenZero w+21618*j+10780+29*k :=
        Nat.le_of_not_gt (fun g => q _ g _ l z)
      have c : r=whenZero w+21618*j+10780+29*k ∧ 29*m=29*k := uniqueHit h j f a p
      exact ⟨rfl,by omega,by omega⟩
    rintro ⟨_,rfl,rfl⟩
    refine ⟨l,z,?_⟩
    intro q f u a p
    have c : q=whenZero w+21618*j+10780+29*k ∧ 29*u=29*k :=
      uniqueHit h j (Nat.le_of_lt f) a p
    omega

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim

namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 3100000
attribute [local irreducible] Rule30.run

theorem summed (v u : Word) (a : List Bool) (b : Bool) (j m r : Nat) :
    Quad.wins (machine.explicit.row (encode v u a b)) j m r ↔ b=true ∧
      m=(v.bit (value a+j)).toNat+(u.bit (value a+j)).toNat ∧
      r=11805+29332*(26*(2^a.length-1)+value a)+21618*j+29*m := by
  have h := width a
  rw [installed,board,exactRow,Quad.race]
  simp only [pair,addressAt]
  rw [Quad.whenZero,count,Word.length,weighted,
    show (address a).width=2^a.length-1 by omega]
  rw [show ∀x y : Nat,1025+x+y+10780=11805+x+y by intros;omega]

theorem result (v u : Word) (a : List Bool) (b : Bool) (j m : Nat) :
    (∃r,Quad.wins (machine.explicit.row (encode v u a b)) j m r) ↔ b=true ∧
      m=(v.bit (value a+j)).toNat+(u.bit (value a+j)).toNat := by
  simp only [summed]
  constructor
  · rintro ⟨_,h,p,_⟩
    exact ⟨h,p⟩
  rintro ⟨h,p⟩
  exact ⟨_,h,p,rfl⟩

end Rule30.Succinct.Charge.Double
