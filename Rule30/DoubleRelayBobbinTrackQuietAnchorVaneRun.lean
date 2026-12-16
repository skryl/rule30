import Rule30.DoubleRelayBobbinTrackQuietAnchorVaneSeed

/-! The moving signal is a genuine high-tap update. At a
selected tick it drives the ordinary stationary detector.
The complete input still reappears on the eastern side. -/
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

variable (u : Word) (b : Bool) (n d : Nat)
local notation "H" => position u
local notation "I" => high n d
local notation "S" => source n d
local notation "X" => data u b n
local notation "Z" => install u b n d
local notation "M" => u.length
local notation "P" => slide u n d
local notation "W" => roll u b

theorem stripe (t : Nat) (j : Int) (l : S+↑t≤j) :
    run Z t j=run (bank u b) t (j-P) := by
  induction t generalizing j with
  | zero => exact stock _ _ _ _ _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show j-1-P=j-P-1 by omega,show j+1-P=j-P+1 by omega]

theorem raw {t : Nat} (e : t≤n) :
    run Z t (I-↑t)=send u b t := by
  rw [stripe _ _ _ _ _ _ (by unfold high;omega),←value,Carrier.ray,
    show I-↑t-P=↑H-↑t by unfold slide;omega]

theorem zero {t : Nat} (e : t<n) : run Z t (I-↑t-1)=false := by
  rw [stripe _ _ _ _ _ _ (by unfold high;omega),
    show I-↑t-1-P=↑H-1-↑t by unfold slide;omega]
  exact guard _ _ _

theorem write {t : Nat} (e : t<n) :
    run Z (t+1) (I-↑(t+1:Nat))=(run Z t (I-↑t-2) ^^ run Z t (I-↑t)) := by
  rw [run,Rule30.step,show I-↑(t+1:Nat)=I-↑t-1 by omega,Int.sub_add_cancel,
    show I-↑t-1-1=I-↑t-2 by omega,zero _ _ _ _ e]
  simp [localRule]

theorem visible {t : Nat} (e : t<n) :
    run Z t (I-↑t-2)=HeadBeacon.carry (Fanout.observe u t) := by
  have h := HeadBeacon.diff W M t (by rw [length];omega)
  rw [roll,List.take_left] at h
  have g := write u b n d e
  rw [raw _ _ _ _ e,raw _ _ _ _ (Nat.le_of_lt e)] at g
  change _=(send u b t ^^ send u b (t+1)) at h
  rw [h,g]
  exact (show ∀x y : Bool,y=(x ^^ (y ^^ x)) by decide) _ _

include d in
theorem launched : (walk X n).testBit 0=send u b n := by
  have h := raw u b n d (Nat.le_refl n)
  rw [same,show I-↑n=S+↑(0:Nat)+↑n by unfold high;omega,Fork.upper] at h
  exact h

theorem report : Report Z (due n d) (send u b n) := by
  rw [same,←launched u b n d]
  exact Fork.report _ _ _

theorem verdict : Watched.alarm.eventually Z ↔ send u b n=true := by
  rw [same,Fork.forward,launched u b n d]

theorem back (t i : Nat) (e : H≤2*n) (h : 2^(Fanout.width (M+1)) ∣ t)
    (l : i<M+1) :
    run Z t (P+↑(tap i)+↑t)=W[i]'(by rw [length];exact l) := by
  rw [stripe _ _ _ _ _ _ (by unfold slide high;omega),
    show P+↑(tap i)+↑t-P=↑(tap i)+↑t by omega]
  exact (Fanout.bits W t (by rwa [length]) i (by rwa [length])).2

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
