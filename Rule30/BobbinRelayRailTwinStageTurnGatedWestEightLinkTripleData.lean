import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleLocal

/-! The last four turns, including the two neighbors west of the NAND. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 14500000
set_option maxRecDepth 12000

def raw (u v e : Bool) : Nat :=
  match u,v,e with
  | false,false,false => 0x35554a0c3c
  | false,false,true  => 0x35554a0c3f
  | false,true,false  => 0x35554a0448
  | false,true,true   => 0x35554a044a
  | true,false,false  => 0x35555ae303
  | true,false,true   => 0x35555ae300
  | true,true,false   => 0x35555aef90
  | true,true,true    => 0x35555aef93

def out (x n : Nat) := evolve x 8 % 2^n
def secondRow (u v e : Bool) := out (raw u v e) 29
def thirdRow (u v e : Bool) := out (secondRow u v e) 20
def fourthRow (u v e : Bool) := out (thirdRow u v e) 11
def pair (e : Bool) : Nat := if e then 1 else 3

theorem masks : ∀(u v e : Bool) (i : Fin 29),
    bit 256 stop i.val (Short.lane u v e+248)=(raw u v e).testBit i.val := by decide +kernel
theorem fixed : ∀(u v e : Bool) (i : Fin 9),
    stock (8-i.val)=(raw u v e).testBit (29+i.val) := by decide +kernel
theorem heads : ∀u v e : Bool,
    Header (raw u v e) 29 eight ∧ Header (secondRow u v e) 20 (first u) ∧
    Header (thirdRow u v e) 11 (second v) ∧ Header (fourthRow u v e) 2 (last true) := by
  unfold Header
  decide +kernel
theorem checks : ∀u v e : Bool,
    Pass (raw u v e) 29 (secondRow u v e) ∧ Pass (secondRow u v e) 20 (thirdRow u v e) ∧
    Pass (thirdRow u v e) 11 (fourthRow u v e) ∧ Pass (fourthRow u v e) 2 (pair e) := by
  unfold Pass
  decide +kernel

theorem data (d : Nat) (u v e : Bool) (w : Nat) :
    let t := distance d-1
    Strip (Rule30.run (board d u v e w) (8*t)) (-↑t) 38 (raw u v e) := by
  dsimp only
  let t := distance d-1
  intro i h
  by_cases a : i<29
  · have g := (meet d u v e w i a).symm.trans (masks u v e ⟨i,a⟩)
    rw [show -↑(distance d-1:Nat)-9*↑(1:Nat)-29+↑i=
      -↑(distance d-1:Nat)-↑(38:Nat)+↑i by omega] at g
    exact g
  have q := (control d u v e w t 1 (by unfold t distance;omega)).1 (37-i) (by omega)
  have b := fixed u v e ⟨i-29,by omega⟩
  dsimp only at b
  rw [show 8-(i-29)=37-i by omega,show 29+(i-29)=i by omega] at b
  rw [show -↑t-1-↑(37-i:Nat)= -↑t-↑(38:Nat)+↑i by omega] at q
  exact q.trans b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
