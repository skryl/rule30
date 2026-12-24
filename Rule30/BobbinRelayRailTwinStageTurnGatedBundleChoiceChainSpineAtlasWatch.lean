import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasCone

/-! The observer gets a half-line at each tick, indexed relative to the last whole stride. The entire sequence of such blocks becomes constant, uniformly in the initial argument. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

variable {r m : Nat}

abbrev Packet (G d : Nat) := Fin (duration G d) → Nat → Bool

def packet (x : Row) (G d r k : Nat) : Packet G d :=
  fun u => trace x G d r k u.val

theorem physical (x : Row) (G d r k : Nat) (u : Fin (duration G d)) (z : Nat) :
    packet x G d r k u z=
      Rule30.run x (duration G d*k+u.val)
        (408+↑r-↑z+↑(duration G d*k:Nat)-↑(width G d 1*k:Nat)) := by
  rw [packet,literal]
  rw [(clock G d k).1,(clock G d k).2]

theorem fixedBlock (h : Room M G) (l : settle G M.d r≤k) (v : settle G M.d r≤m)
    (i j : Nat) :
    packet (rowAt M G i) G M.d r k=packet (rowAt M G j) G M.d r m := by
  funext u
  exact block h l v u.isLt i j

def beamBit (x : Row) (G d r : Nat) (offset : Fin (duration G d) → Nat) (t : Nat)
    (h : 0<duration G d) : Bool :=
  let u : Fin (duration G d) := ⟨t%duration G d,Nat.mod_lt t h⟩
  packet x G d r (t/duration G d) u (offset u)

theorem bitAt (x : Row) (G d r : Nat) (offset : Fin (duration G d) → Nat) (t : Nat)
    (h : 0<duration G d) :
    let k := t/duration G d
    let u : Fin (duration G d) := ⟨t%duration G d,Nat.mod_lt t h⟩
    beamBit x G d r offset t h=
      Rule30.run x t (408+↑r-↑(offset u)+↑(duration G d*k:Nat)-↑(width G d 1*k:Nat)) := by
  dsimp only [beamBit]
  rw [physical,Nat.div_add_mod]

def cutoff (G d r : Nat) := duration G d*settle G d r

theorem cycle (h : Room M G) (i r t : Nat) (offset : Fin (duration G M.d) → Nat)
    (g : 0<duration G M.d) (l : cutoff G M.d r≤t) :
    beamBit (rowAt M G i) G M.d r offset (t+duration G M.d) g=
      beamBit (rowAt M G i) G M.d r offset t g := by
  have a : settle G M.d r≤t/duration G M.d := (Nat.le_div_iff_mul_le g).mpr
    (by rw [Nat.mul_comm];exact l)
  have b : settle G M.d r≤(t+duration G M.d)/duration G M.d :=
    (Nat.le_div_iff_mul_le g).mpr (Nat.le_trans ((Nat.le_div_iff_mul_le g).mp a) (Nat.le_add_right _ _))
  dsimp only [beamBit]
  rw [fixedBlock h b a i i]
  have e : (⟨(t+duration G M.d)%duration G M.d,Nat.mod_lt _ g⟩ : Fin (duration G M.d))=
      ⟨t%duration G M.d,Nat.mod_lt _ g⟩ := Fin.ext (Nat.add_mod_right _ _)
  rw [e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
