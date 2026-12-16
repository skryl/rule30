import Rule30.DoubleRelayBobbinTrackQuietAnchorVaneRun

/-! A launch needs agreement only through the incoming raw
site. Arbitrary finite extra activity to the east is allowed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Motion.Vault.Ray (Report walk)
open Counter (tap)
open HeadBeacon (status)
set_option Elab.async false
open Watched.Control
open Watched.Control.Motion.Vault.Ray (readout letter walked)
open Watched.Control.FeedRail renaming shift → railShift
open Fork (source budget due tip)

open Fork (cable waitFor)
open Watched (alarm alarm_iff)
open Carrier (Agree)

theorem extension {b d x t r : Nat} {z : Row}
    (a : Agree (tip b d) (run z t) (cable b d x)) (fit : t+d+560≤b)
    (h : ∀i>tip b d+↑r, run z t i=false) :
    Report z (t+waitFor b d) (x.testBit 0) := by
  let j := tip b d
  let k := Plan.Packed.pack (fun i : Nat => run z t (j+↑i)) (r+2)
  let y := cable b d k
  have same (i : Int) (f : i≤j+↑r+1) : run z t i=y i := by
    by_cases s : i<j
    · rw [a i (by omega),Fork.flat,show y=cable b d k from rfl,Fork.flat,
        railShift,railShift,build,build]
      unfold j tip at s
      rw [if_pos (by omega),if_pos (by omega)]
    obtain ⟨v,rfl⟩ : ∃v : Nat,i=j+↑v := ⟨(i-j).toNat,by omega⟩
    dsimp only [y,k,j]
    rw [Fork.flat,railShift,tip,show ∀i : Nat,(↑i:Int)+1+↑v-↑i=1+↑v by intro;omega,
      Watched.Control.right,Plan.Packed.pack_bit,decide_eq_true (by omega : v<r+2),Bool.true_and]
  have kzero : k.testBit 0=x.testBit 0 := by
    rw [←Fork.bit b d k,←Fork.bit b d x,←a j (Int.le_refl _)]
    exact (same j (by omega)).symm
  have all : run z t=y := by
    funext i
    by_cases f : i≤j+↑r+1
    · exact same i f
    obtain ⟨v,rfl⟩ : ∃v : Nat,i=j+↑v := ⟨(i-j).toNat,by omega⟩
    dsimp only [y,k,j]
    rw [h _ (by unfold j at f;omega),Fork.flat,railShift,tip,
      show ∀i : Nat,(↑i:Int)+1+↑v-↑i=1+↑v by intro;omega,Watched.Control.right,
      Plan.Packed.pack_bit,decide_eq_false (by omega : ¬v<r+2)]
    rfl
  rw [←kzero]
  exact Fork.receive all fit

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
