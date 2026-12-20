import Rule30.TrackSpoolQuotientDelayTrailRead
import Rule30.TrackSpoolQuotientDelaySpreadMark
import Rule30.TrackSpoolQuotientDelayPaceChargeWide

/-!
Generate the entire serial track in the west of the pulse, with
the original receiver and the separator's low bit still available.
The contact is the first appearance of one unclocked byte. Its
occurrence is guaranteed, independently of every control choice.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Panel
variable (p : Panel)
def board (v : Code) (n : Nat) := Pace.Halve.board p.patch 164 (Spread.align v n)

variable (v : Code) (n : Nat)
theorem ready :
    Time.west (p.board v n) 0=p.initial ∧
    Strip (p.board v n) (0-↑p.width) p.width p.word := by
  have r := (Pace.Halve.exterior p.patch 164 (Spread.align v n)).1
  constructor
  · funext i
    exact r _ (show (0:Int)-1-↑i<164-164 by omega)
  intro i l
  exact (r _ (by omega)).trans (p.strip i l)

theorem finite :
    (∀i : Int,i< (-1:Int)-(p.width:Int) → p.board v n i=false) ∧
    ∀i,Pace.top 164 (Spread.align v n)+2521≤i → p.board v n i=false := by
  obtain ⟨r,z⟩ := Pace.Halve.exterior p.patch 164 (Spread.align v n)
  refine ⟨?_,z⟩
  intro i l
  rw [board,r _ (by omega),patch,if_pos (by omega),decide_eq_false (by omega)]

theorem placed :
    Front (p.board v n) 0 (Spread.time v n) (parity (Pace.Halve.value v)) := by
  have h := Pace.Halve.quotient p.patch 164 (Spread.align v n)
  rw [(Spread.neutral v n).2] at h
  exact h

theorem contact :
    let a := parity (Pace.Halve.value v)
    Strip (frame (p.board v n) (Spread.time v n)) 0 (Pace.Charge.room a) (Pace.Charge.word a) := by
  have h := Pace.Charge.large p.patch 164 (Spread.align v n)
  rw [(Spread.neutral v n).2] at h
  exact h

theorem first :
    Spread.mark (frame (p.board v n) (Spread.time v n)) 0 ∧
    ∀s<Spread.time v n,¬Spread.mark (frame (p.board v n) s) 0 := by
  have h := p.placed v n
  exact ⟨Spread.entry h,fun _ r => Spread.before h (by unfold Spread.time Pace.Halve.time;omega) r⟩

theorem west :
    ∀k<p.dial.tap n,Time.west (frame (p.board v n) (Spread.time v n)) 0 k=
      p.raw (Pace.Halve.value v/2) k := by
  intro k l
  obtain ⟨d,e⟩ := (Spread.neutral v n).1
  rw [Spread.physical (p.placed v n).1,(p.ready v n).1,Spread.time,Pace.Halve.time,e,
    (Spread.neutral v n).2,Nat.add_comm (2^n*d),←p.concrete,p.lower _ _ _ _ l]

end Panel

namespace Format
variable (f : Format)

theorem runTrack (m : Nat) (w : Word) (v : Code) (h : m≤f.limit)
    (e : Pace.Halve.value v/2=m+f.pack 0 w) :
    let n := f.level w.length
    f.Track (frame (f.panel.board v n) (Spread.time v n)) 0 m w := by
  apply f.serial _ _ _ (by rw [cap];omega)
  intro k l
  rw [Nat.zero_add] at l
  rw [f.panel.west _ _ _ l,e]

end Format
end Rule30.TrackSpool.Quotient.Delay.Trail
