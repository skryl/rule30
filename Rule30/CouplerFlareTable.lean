import Rule30.CouplerFlareTrack

/-! Every replacement of the generated word. All sixteen masks
have a first catch. Only the unedited row has the original date. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

open Resend (scan sample arrival)

def slot (f : Fault) := match f.val with
  | 0 => 95
  | 1 => 126
  | 2 | 4 | 7 | 14 | 15 => 74
  | 10 | 12 => 64
  | _ => 67

def date (f : Fault) := 176+(11*slot f+9)
def test (f : Fault) := scan (fun _ => false) (fun j => decide (j≠slot f))
  0 (slot f+1) (walkEdit f 6)

theorem verified (f : Fault) : test f=true := by
  have cases : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨
      f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by
    revert f;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.Coupler.FlareMark
