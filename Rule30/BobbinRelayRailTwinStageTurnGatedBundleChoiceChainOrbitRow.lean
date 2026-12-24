import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitSlab
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainRead

/-! An explicit ordinary row. Only a finite eastern prefix and j copies of the positive record vary with the inputs. The western remainder repeats a fixed zero record and the east is blank. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {n i j B : Nat} {f : Tape → Tape}

def stripe (j : Nat) : Tape := fun z => slab (j-z/21796 != 0) (z%21796)

def literal (f : Tape → Tape) (n B j : Nat) :=
  Rec.concat (steps (f (seed 1)) (28+15*B)) n (stripe j)

def launch (f : Tape → Tape) (n B j : Nat) := Double.config (literal f n B j) n

theorem aligned (p : Supports f n B i j) : literal f n B j=start f n B := by
  funext q
  rw [literal,Rec.concat]
  split
  · rw [start,through (agrees f n 0) _ _ (by unfold bound stop;omega),part,←steps_add]
    rfl
  rename_i e
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [Nat.add_sub_cancel_left,stripe]
  have h := record p (z/21796) (z%21796) (Nat.mod_lt _ (by decide))
  rw [stop,Nat.add_assoc,Nat.div_add_mod] at h
  exact h.symm

theorem blank (f : Tape → Tape) (n B j : Nat) (a : Int) (h : ↑(n+407:Nat)<a) :
    launch f n B j a=false := by
  rw [launch,Double.config,RingScan.blank _ _ (by omega)]

def background (a : Int) := slab false (((407-a)%21796).toNat)

theorem west (f : Tape → Tape) (n B j : Nat) (a : Int) (h : a≤407-21796*↑j) :
    launch f n B j a=background a := by
  have k : j≤(407-a).toNat/21796 := by omega
  rw [launch,Double.config,RingScan.row,if_neg (by omega),literal,Rec.concat,
    if_neg (by omega),show (-(a-↑(n+407:Nat))).toNat-n=(407-a).toNat by omega,
    stripe,Nat.sub_eq_zero_of_le k,background,
    show (407-a).toNat%21796=((407-a)%21796).toNat by omega]
  rfl

theorem repeats (a : Int) : background (a-21796)=background a := by
  unfold background
  rw [show (407-(a-21796))%21796=(407-a)%21796 by omega]

theorem transfer (p : Supports f n B i j) (r k t q : Nat) (u : r<k) (h : q<21926) :
    Rule30.run (launch f n B j) t (↑t+407-21796*↑r-↑q)=
      see (row f n k) k r (age r+(15*B+t)) q := by
  rw [sight _ _ _ _ (Nat.le_of_lt u) h,tailAt,if_neg (by omega)]
  rw [launch,aligned p,Double.translate,←visible f n _ _ _ h,steps_add]
  change _=steps (start f n B) t (stop n r+q)
  rw [←run_eq]
  dsimp only [atTime,Cascade.frame,stop]
  congr 1;omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
