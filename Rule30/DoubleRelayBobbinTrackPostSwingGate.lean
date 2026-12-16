import Rule30.DoubleRelayBobbinTrackPostSwingWatch
import Rule30.TrackChimeCrossbarCausal
import Rule30.TrackChimeCrossbarAlarm
import Rule30.TrackChimeCrankRead

/-! A recurring physical detector for two different steering controls. Cutting
one generated wire selects the entire tail, without an installed receiver tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Swing
open Quick.Seven.Library
open Quick.Seven.Library.Steer (Present wall run_wall)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

open TrackChime

def reports (x : Row) (cut : Nat) := ∃ t≥cut, alarm x 0 t

namespace Gate
open Crossbar (J install overwrite mount)
variable (m r : Nat) (a b z : Bool)

theorem force (cut : Nat) : reports (overwrite m r a b z) cut ↔ z=true := by
  have := Crossbar.modulus r
  cases z
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,_,h⟩
    exact silent (Crossbar.initial m r a b false)
      (show Present (run (overwrite m r a b false) 55) (↑(J r)+6) true from
        Crossbar.directed _ _ _ _ _) (by omega) (by omega) t h
  · exact iff_of_true (late (show Present (run (overwrite m r a b true) 131)
      (↑(J r)-12) false from Crossbar.directed _ _ _ _ _) 0 cut) rfl

theorem guard {t : Nat} (a₀ : alarm (install m r a b) 0 t) : J r ≤ t+11 := by
  have eq : ∀ y<(↑(J r):Int), install m r a b y=wall 0 y := by
    intro y l
    rw [Crossbar.lower _ _ _ _ _ l,wall,Int.sub_zero]
  exact Classical.byContradiction fun no => before eq (by omega) a₀

theorem output (cut : Nat) : reports (install m r a b) cut ↔ (a&&b)=true := by
  constructor
  · rintro ⟨t,_,h⟩
    have l := guard m r a b h
    have := Crossbar.modulus r
    apply (force m r a b (a&&b) 0).mp
    rw [Crossbar.untouched]
    exact ⟨t-11,by omega,(shift _ _ _ _).mpr (by rwa [show 11+(t-11)=t by omega])⟩
  · intro e
    have v := (force m r a b (a&&b) cut).mpr e
    rw [Crossbar.untouched] at v
    obtain ⟨t,ht,h⟩ := v
    exact ⟨11+t,by omega,(shift _ _ _ _).mp h⟩

theorem agreement (cut : Nat) : reports (install m r a b) cut ↔
    ∃ i,(mount m r a b).bit i=true ∧ (mount m r a b).bit (i+10)=true ∧
      (mount m r a b).bit (i+20)=true :=
  (output m r a b cut).trans
    ((Crossbar.exactSignal m r a b).symm.trans (Crossbar.agreement m r a b))

end Gate

namespace Turn
open Crank (J install mount T destination)
variable (m : Nat) (a b : Bool)

theorem output (cut : Nat) : reports (install m b) cut ↔ b=false := by
  cases b
  · exact iff_of_true (late (Crank.contact m false) 0 cut) rfl
  · refine iff_of_false ?_ (by decide)
    rw [Crank.sameEast]
    rintro ⟨t,_,h⟩
    exact quiet (Crank.ready m) (by unfold J; omega) t h

theorem force (cut : Nat) :
    reports (Crank.set (run (install m a) (T m)) (↑(destination m)+1) b) cut ↔
      b=false := by
  rw [Crank.intervention]
  cases b
  · exact iff_of_true (recurring (Crank.contact m false) 0 cut) rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,_,h⟩
    have lo : 10<(destination m:Int) := by unfold destination Crank.J;omega
    exact quiet (Crank.contact m true) (by omega) t h

theorem agreement (cut : Nat) : reports (install m b) cut ↔
    ∃ i,(mount m b).bit i=true ∧ (mount m b).bit (i+10)=true ∧
      (mount m b).bit (i+20)=true :=
  (output m b cut).trans ((Crank.seen m b).symm.trans (Crank.agreement m b))

end Turn

end Rule30.DoubleRelay.Bobbin.Track.Post.Swing
