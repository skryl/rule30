import Rule30.DoubleRelayBobbinTrackQuietAnchorWaveBoard

/-! One tick before a Fork launch the low one shields
the controller from either newly computed operand. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false
open Watched.Control (build Rail Code)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control hiding hop
open Watched.Control.Motion (compile)
open Watched.Control.Motion.Vault.Ray (slide wire across)
open Fork (hit toggle)

def target (t d : Nat) := compile (Fork.cmd d) (Fork.back (Fork.budget (t+1) d))
def location (t d : Nat) := Fork.origin (t+1) d+t

theorem earlier (t d x : Nat) :
    run (Fork.row (t+1) d x) t=railShift (location t d)
      (build (slide (target t d) (walk x t)) (walk x t)) := by
  funext i
  rw [Fork.row,Watched.Control.FeedRail.moved,railShift,railShift,Fork.west,wire]
  have z := congrFun (across x t (slide (target t d) (walk x t))) (i-↑(location t d))
  rw [Diagonal.Packets.Ground.right,
    show i-↑(location t d)+↑t=i-↑(Fork.origin (t+1) d) by unfold location;omega] at z
  exact z

theorem advances (t d x y : Nat) (a : x.testBit 0=true) (b : y.testBit 0=true) :
    run (railShift (location t d) (build (slide (target t d) x) y)) 1=
      Fork.cable (Fork.budget (t+1) d) d (hop y) := by
  have l : letter x=letter y := by rw [letter,letter,a,b,Bool.true_or,Bool.true_or]
  rw [Watched.Control.Motion.Vault.Ray.slide_eq l,Fork.flat,←Fork.large]
  funext i
  rw [Watched.Control.FeedRail.moved,railShift,railShift]
  have z := congrFun (Watched.Control.Motion.Vault.Ray.advance (target t d) y)
    (i-↑(Fork.origin (t+1) d+(t+1):Nat))
  rw [Diagonal.Packets.Ground.right,
    show i-↑(Fork.origin (t+1) d+(t+1):Nat)+↑(1:Nat)=i-↑(location t d)
      by unfold location;omega] at z
  exact z

theorem insert (p x i : Nat) (u : Rail) (a : Bool) :
    hit (railShift p (build u x)) (↑p+1+↑i) a=
    railShift p (build u (toggle x i a)) := by
  funext j
  rw [hit,railShift,railShift,build,build]
  by_cases s : j≤↑p
  · rw [if_neg (by omega),if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega : ¬j-↑p≤0),if_neg (by omega : ¬j-↑p≤0)]
  have r : i=(j-↑p-1).toNat ↔ j=↑p+1+↑i := by omega
  cases a
  · simp [toggle]
  simp only [toggle,if_true,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rename_i h
    rw [decide_eq_true (r.mpr h)]
  next h => rw [decide_eq_false (mt r.mp h),Bool.xor_false]

theorem decoded (x i j : Nat) (a : Bool) :
    (toggle x i a).testBit j=(x.testBit j ^^ (if j=i then a else false)) := by
  cases a
  · simp [toggle]
  rw [toggle,if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=j
  · subst i;simp
  simp [h,Ne.symm h]

def mix (x : Nat) (r s : Bool) := toggle (toggle x 1 s) 2 r

theorem switch (x : Nat) (r s : Bool) :
    (mix x r s).testBit 0=x.testBit 0 ∧
    (mix x r s).testBit 1=(x.testBit 1 ^^ s) ∧
    (mix x r s).testBit 2=(x.testBit 2 ^^ r) := by
  simp only [mix,decoded]
  simp

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
