import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkStock

/-!
A 72-cell payload. Only the final nineteen positions include input
literals, and the two input masks are disjoint. Two preceding
command-8 turns establish the alignment for the transport theorem.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

def lead : List Op := [⟨3,false⟩,⟨1,false⟩,⟨4,true⟩,⟨2,false⟩]
def program (u v : Bool) := lead ++ packet u v false
def concrete (u v : Bool) := pack (fun i => row 2 (program u v) (18+i)) 72
def plain : Nat := 0x62041caf91407b7b68
def leftMask : Nat := 0x6c89e0000000000000
def rightMask : Nat := 0x924000000000000000
def body (u v : Bool) := plain ^^^ (if u then leftMask else 0) ^^^ (if v then rightMask else 0)
def literal (u v : Bool) (i : Nat) :=
  plain.testBit i ^^ (if leftMask.testBit i then u else if rightMask.testBit i then v else false)

theorem separate : leftMask &&& rightMask=0 ∧ leftMask%2^53=0 ∧ rightMask%2^53=0 := by
  decide +kernel

theorem seed_cells : ∀u v : Bool, concrete u v=body u v := by decide +kernel

theorem small (u v : Bool) (i : Nat) (h : i<72) :
    row 2 (program u v) (18+i)=literal u v i := by
  have a : ∀(u v : Bool) (j : Fin 72), (body u v).testBit j.val=literal u v j.val :=
    by decide +kernel
  have b := congrArg (fun x : Nat => x.testBit i) (seed_cells u v)
  change (concrete u v).testBit i=(body u v).testBit i at b
  rw [concrete,pack_bit,decide_eq_true h,Bool.true_and] at b
  exact b.trans (a u v ⟨i,h⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
