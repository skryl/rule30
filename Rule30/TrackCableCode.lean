import Rule30.TrackCableLine

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

structure Message where
  high : Bool
  fresh : Bool

open Classical in
noncomputable def code (u : Word) (t : Nat) : Message :=
  let d := TrackRay.length u t
  ⟨decide (phase (place u) t d=0),decide (¬Known (place u) t d)⟩

variable {u : Word} (h : u≠[]) {t j : Nat}

theorem sent (z : EndAt (place u) t j) :
    ((code u t).high=true ↔ phase (place u) t j=0) ∧
      ((code u t).fresh=true ↔ ¬Known (place u) t j) := by
  classical
  rw [(TrackStation.exactEnd ..).mp z,code]
  exact ⟨decide_eq_true_iff,decide_eq_true_iff⟩

include h in
theorem pulse : (code u t).fresh=true ↔ Record (reading u) t := by
  have f := TrackStation.terminal u t
  rw [(sent f).2,←TrackStation.fresh h]
  exact ⟨fun g => ⟨_,f,g⟩,by
    rintro ⟨_,v,l⟩
    rw [First.unique f v];exact l⟩

include h in
theorem grade (v : TrackRay.length u t=depth j) :
    (code u t).high=true ↔ j%3=0 := by
  have l := TrackStation.label v
  have p := TrackStation.cost u t
  rw [l] at p
  rw [(sent (TrackStation.terminal u t)).1,v,count h j p]

include h in
/-- Three ranks per command. The two possible grades at the
first arrival are j+1 and j+3. No rank counter is transmitted. -/
theorem decision {b : Bool} {v : Word} (m : j%3=0) (e : epoch u+t=launch j (b::v)) :
    (code u (t+2^j)).high=b := by
  have z := grade h (TrackRay.hits e).1
  cases b
  · simp at z
    exact Bool.eq_false_iff.mpr (fun a => by have := z.mp a;omega)
  exact z.mpr (by simp;omega)

end Rule30.TrackCable
