import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasGraph

/-! Clean factors independent of the counters place a requested initial state beyond any given horizon on the same row. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {m : Nat}

def factor (i k : Nat) := 13+6*(i+k)

theorem valid (i k : Nat) : clean (factor i k) := by unfold clean factor; omega

theorem enough (i k : Nat) (c : Two.Ray.State m) : i+k≤encode (factor i k) c := by
  have a := lower (valid i k) c.x c.y
  have b : 0<Two.Prime.pack c.x c.y :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have u := Nat.le_mul_of_pos_right (factor i k) b
  have v := Nat.le_mul_of_pos_left (value (factor i k) c.x c.y) (Nat.succ_pos m)
  have t : i+k≤value (factor i k) c.x c.y := by
    have z : i+k+12≤factor i k := by unfold factor; omega
    exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_trans z u) (Nat.le_of_eq a.symm))
  exact Nat.le_trans (Nat.le_trans t v) (Nat.le_add_left _ c.pc.val)

def slot (m i k : Nat) (c : Two.Ray.State m) :=
  point (budget (Two.Residue.radix m)) (Two.Residue.radix m) (encode (factor i k) c-i)

theorem beyond (i k : Nat) (c : Two.Ray.State m) : k≤(slot m i k c).1 := by
  have r := enough i k c
  exact Nat.le_trans (show k≤encode (factor i k) c-i by omega)
    (goes (by unfold budget;omega) (by unfold Two.Residue.radix;omega) _)

theorem loaded (u : Two.Ray.Table m) (i k : Nat) (c : Two.Ray.State m) :
    let M := compile u
    let G := budget M.d
    Live (rowAt M G i) M G (encode (factor i k) c) (slot m i k c) :=
  by
    have a := suffix (M:=compile u) (i:=i) (j:=Spine.encode (factor i k) c)
      (room u) (Nat.le_trans (Nat.le_add_right i k) (enough i k c))
    exact a

theorem restart (u : Two.Ray.Table m) (i k : Nat) (c : Two.Ray.State m) :
    let M := compile u
    let G := budget M.d
    Ends (rowAt M G i) G M.d (slot m i k c) ↔ Halts (Two.step u) (Two.stopped u) c :=
  (Spine.equivalent (i:=Spine.encode (factor i k) c) (room u) (growing u) (by unfold budget; omega) (loaded u i k c)).trans
    (faithful u c (valid i k))

theorem now (u : Two.Ray.Table m) (i k : Nat) (c : Two.Ray.State m) :
    let M := compile u
    let G := budget M.d
    stop (rowAt M G i) G M.d (slot m i k c) ↔ Two.stopped u c :=
  (Spine.stopped (i:=Spine.encode (factor i k) c) (room u) (by unfold budget; omega) (loaded u i k c)).trans (Spine.test u (factor i k) c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
