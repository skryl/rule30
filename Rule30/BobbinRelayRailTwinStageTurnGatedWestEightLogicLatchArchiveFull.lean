import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchArchiveRun
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchFull

/-!
An infinite family of later physical additions on the original three
input launches. The dates and translations are common to all eight
inputs. Their spacing is a sufficient return bound, not a cost claim.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
set_option Elab.async false
set_option maxHeartbeats 1000000

variable (d e f : Bool)

theorem width : Third.launch d e f < 2^2219 := by
  cases d <;> cases e <;> cases f <;> decide +kernel

/-- The complete region of interest is returned, including all
intermediate gates. The copied inputs are taken from the same orbit. -/
theorem cylinder (j r t : Nat) (p : Int) (ht : t≤31280) (hp : -3997≤p) :
    let m := date 2219 245 j r
    let x := row (Third.launch d e f)
    Rule30.run x (128*m+t) (128*↑m+p)=Rule30.run x t p := by
  let m := date 2219 245 j r
  have s : Saved (Third.launch d e f) 245 m 0 :=
    returnAt (width d e f) (Nat.zero_le j) r
  have b := s t (p-3) (by unfold span;omega)
  unfold view pos at b
  rw [show (3:Int)+128*↑m-144*↑(0:Nat)+(p-3)=128*↑m+p by omega,
    show (3:Int)+128*↑(0:Nat)-144*↑(0:Nat)+(p-3)=p by omega,
    show 128*0+t=t by omega] at b
  exact b

theorem again (j r : Nat) :
    let m := date 2219 245 j r
    let x := row (Third.launch d e f)
    (Rule30.run x (128*m+27136) (128*↑m+(-3389))).toNat+
      2*(Rule30.run x (128*m+31232) (128*↑m+(-3901))).toNat=
      d.toNat+e.toNat+f.toNat := by
  dsimp only
  rw [cylinder d e f j r _ _ (by decide) (by decide),
    cylinder d e f j r _ _ (by decide) (by decide)]
  exact Third.fullAdder d e f

theorem delayed (j r : Nat) : r≤date 2219 245 j r := by
  have a := wide 2219 245 (level 2219 245 j)
  have b := Nat.mul_le_mul_left r (show 1≤gap 2219 245 (level 2219 245 j) by omega)
  rw [Nat.mul_one] at b
  unfold date
  omega

/-- Arbitrarily many disjoint synchronized gate trains at dates when
one train adds the three original inputs again. The register positions
vary with the date. No post-launch instruction is required. -/
theorem together (j r : Nat) :
    let m := date 2219 245 j r
    let x := row (Third.launch d e f)
    (∀i≤j, Window x (128*m) (pos m (level 2219 245 i)) (span 245 (level 2219 245 i))) ∧
    (Rule30.run x (128*m+27136) (128*↑m+(-3389))).toNat+
      2*(Rule30.run x (128*m+31232) (128*↑m+(-3901))).toNat=
      d.toNat+e.toNat+f.toNat := by
  exact ⟨(parallel (Third.active d e f) (width d e f) 245 j r).2.1,again d e f j r⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
