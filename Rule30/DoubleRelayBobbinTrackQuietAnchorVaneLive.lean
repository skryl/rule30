import Rule30.DoubleRelayBobbinTrackQuietAnchorVaneLoose

/-! A single flip of the high tap works at every tick up to
and including launch. The input suffix to the east can keep
evolving from its old state. -/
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

def edit (u : Word) (b : Bool) (n d t : Nat) (c : Bool) :=
  Fork.hit (run (install u b n d) t) (high n d-↑t) c

theorem vanish {x : Row} {j : Int} (h : ∀i>j,x i=false) (t : Nat) :
    ∀i>j+↑t,run x t i=false := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro i f
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

variable (u : Word) (b : Bool) (n d : Nat)
local notation "H" => position u
local notation "I" => high n d
local notation "S" => source n d
local notation "X" => data u b n
local notation "Z" => install u b n d
local notation "M" => u.length
local notation "P" => slide u n d
local notation "W" => roll u b
variable (t : Nat) (c : Bool)
local notation "Y" => edit u b n d t c
local notation "Q" => install u (b ^^ c) n d

theorem changed (l : t≤n) : Carrier.Agree (I-↑t) Y (run Q t) := by
  have p : Carrier.Agree (I-1) Z Q := fun j h => outside u _ _ n d j (by omega)
  intro j h
  by_cases f : j=I-↑t
  · rw [f,edit,Fork.at_site,raw _ _ _ _ l,raw _ _ _ _ l,opposite]
  rw [edit,Fork.hit,if_neg f]
  have e := p.after t (j+↑t) (by omega)
  rwa [Carrier.ray,Carrier.ray,Int.add_sub_cancel] at e

theorem through (l : t≤n) (s : Nat) (e : t+s≤n) :
    run Y s (I-↑(t+s:Nat))=(send u b (t+s) ^^ c) := by
  have a := (changed u b n d t c l).after s (I-↑t) (Int.le_refl _)
  rw [Carrier.ray,Carrier.ray,←run_add,show I-↑t-↑s=I-↑(t+s:Nat) by omega,
    raw _ _ _ _ e,opposite] at a
  exact a

theorem intervene (l : t≤n) :
    Report Y (due n d-t) (send u b n ^^ c) := by
  have a : Carrier.Agree (tip (budget n d) d) (run Y (n-t))
      (Fork.cable (budget n d) d (walk (data u (b ^^ c) n) n)) := by
    intro i f
    rw [←Fork.align] at f
    have e := (changed u b n d t c l).after (n-t) (i+↑(n-t:Nat)) (by unfold high;omega)
    rwa [Carrier.ray,Carrier.ray,Int.add_sub_cancel,←run_add,Nat.add_sub_of_le l,
      same,Fork.launch] at e
  have g : ∀i>I,Z i=false := by
    intro i f
    rw [stock _ _ _ _ _ (by unfold high at f;omega),blank _ _ _ (by unfold slide;omega)]
  have q : ∀i>I+↑t,Y i=false := by
    intro i f
    rw [edit,Fork.hit,if_neg (by omega),vanish g t _ f]
  have r := extension (r:=2*n) a (by unfold budget;omega) (fun i h => vanish q (n-t) _ (by
    rw [←Fork.align] at h;unfold high;omega))
  rwa [launched u (b ^^ c) n d,opposite,
    show n-t+Fork.waitFor (budget n d) d=due n d-t by unfold due;omega] at r

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
