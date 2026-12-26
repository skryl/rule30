import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkDelay
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkSeed

/-!
An isolated 72-site patch can move arbitrarily far west into the
period-67 stock. The first n turns continue executing command 8 on
the incoming word. The patch then supplies two literal operands to
one fixed physical AND. Cutting back to the same period on the
west is justified only through this read and its eastern cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link

set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

def wait (d : Nat) := 2+period 72*d
def westSide (n : Nat) (u v : Bool) (j : Nat) :=
  if 9*n≤j ∧ j<9*n+72 then literal u v (j-9*n) else stock j
def board (n : Nat) (u v : Bool) (w : Nat) : Row := fun i =>
  if i<0 then westSide n u v (-1-i).toNat else w.testBit i.toNat

theorem unbounded (d : Nat) : d<wait d := by
  have a : 0<period 72 := by rw [periodBound];decide
  have h := Nat.mul_le_mul_right d a
  rw [Nat.one_mul] at h
  unfold wait
  omega

theorem eastCone {x y : Row} {i : Int} (e : ∀j≥i,x j=y j) (t : Nat) (p : Int)
    (l : i+↑t≤p) : Rule30.run x t p=Rule30.run y t p := by
  induction t generalizing p with
  | zero => exact e _ (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

variable (d : Nat) (u v : Bool) (w : Nat)

theorem placed (j : Nat) (h : j<9*wait d+72) :
    westSide (wait d) u v j=row (wait d) (program u v) j := by
  by_cases a : j<9*wait d
  · rw [westSide,if_neg (by omega),regular _ _ _ a]
  rw [westSide,if_pos (by omega)]
  have e := travel (program u v) 72 d (j-9*wait d) (by omega)
  change row (wait d) _ (9*wait d+(j-9*wait d))=
    row 2 _ (18+(j-9*wait d)) at e
  rw [Nat.add_sub_of_le (by omega),small _ _ _ (by omega)] at e
  exact e.symm

theorem covered (i : Int) (hi : -9*(↑(wait d):Int)-72≤i) :
    board (wait d) u v w i=launchWord (delay (wait d) (program u v)) w i := by
  by_cases h : i<0
  · rw [board,launchWord,load,if_pos h,if_pos h,placed _ _ _ _ (by omega)]
    rfl
  rw [board,launchWord,load,seed,if_neg h,if_neg h,if_neg h]

theorem matched (t j : Nat) (l : t≤wait d+8) :
    pin (board (wait d) u v w) t j=pin (launchWord (delay (wait d) (program u v)) w) t j :=
  eastCone (covered d u v w) _ _ (by omega)

theorem sent : Arrive (board (wait d) u v w) (wait d+4) u v false := by
  let p := List.replicate (wait d) eight ++ lead
  have e := run p [] w u v false
  rw [List.append_nil,show p.length=wait d+4 by
        rw [show p=List.replicate (wait d) eight ++ lead by rfl,List.length_append,
          List.length_replicate,show lead.length=4 by rfl],
      show p++packet u v false=delay (wait d) (program u v) by
        unfold p delay program;rw [List.append_assoc]] at e
  rw [Arrive,matched _ _ _ _ _ _ (by omega),matched _ _ _ _ _ _ (by omega),
    matched _ _ _ _ _ _ (by omega),matched _ _ _ _ _ _ (by omega)]
  exact e

theorem running (k j : Nat) (l : k≤wait d) :
    pin (board (wait d) u v w) k j=(compute (List.replicate k eight) w).testBit j := by
  rw [matched _ _ _ _ _ _ (by omega),delay]
  have e : List.replicate (wait d) eight=
      List.replicate k eight ++ List.replicate (wait d-k) eight := by
    conv => lhs;rw [←Nat.add_sub_of_le l]
    rw [List.replicate_append_replicate]
  rw [e,List.append_assoc]
  have h := atPin (List.replicate k eight)
    (List.replicate (wait d-k) eight ++ program u v) w j
  rwa [List.length_replicate] at h

theorem output : pin (board (wait d) u v w) (wait d+8) 0=(u && v) := by
  have e := (sent d u v w).2.2.2
  rwa [Bool.xor_false] at e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
