import Rule30.TrackLyricWestRapidFixedLimit
import Rule30.TrackLyricWestShadowExample

/-! The loop's unanchored empty pair persists under the faster path,
but the reader on that orbit never reports. The tested terminal date
and site for the positive input are explicit calendar identities. -/
namespace Rule30.TrackLyric.West.Rapid.Sample
open Rotor.Front.Pair.Compass
open Example (p x y)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1350

theorem real : ∃i,i<Slots.span p 57 ∧ signal p x (date p 57 i 5)=true ∧
    rings p (signal p x) (date p 57 i 5) ∧ ∀s,rings p (signal p x) s → s=date p 57 i 5 := by
  have b := kickoff p [] (by decide)
  have e : line p [true] 1=[false] := rfl
  obtain ⟨t,o,_,_,a⟩ := step b (by simp) e
  have h := (measured o).2
  rw [show line p [true] (1+1)=[] from rfl] at h
  have d : t/period p=57 := Nat.add_right_cancel (h.trans Shadow.live.symm)
  rw [d] at a
  exact done Shadow.live (by decide) a

theorem silent (t : Nat) : ¬rings p (signal p y) t :=
  fun h => Example.forever ((all p [true] (by decide)).mp ⟨t,h⟩)

theorem missed : ∃i,i<Slots.span p 9 ∧ pair p (signal p y) 9 i true=(true,false) ∧
    (∀j,j<i → pair p (signal p y) 9 j true=(false,false)) ∧
    ¬rings p (signal p y) (date p 9 i 5) := by
  obtain ⟨i,g,e,h⟩ := first p Shadow.fake true
  exact ⟨i,g,e,h,silent _⟩

theorem calendar : date p 57 33 5=2089670245156274176 ∧
    path p 2089670245156274176=2089670245156274140 := by
  have h : level 57=5 := by
    have a : 5≤Nat.log2 58 := (Nat.le_log2 (by decide)).mpr (by decide)
    have b : Nat.log2 58<6 := (Nat.log2_lt (by decide)).mpr (by decide)
    change Nat.log2 58=5;omega
  have b : Slots.span p 57=67108864 := by rw [wide,Example.same,pitch,h];rfl
  have d : date p 57 33 5=2089670245156274176 := by
    rw [date,Example.same,strobe,pitch,h,Slots.exponent,Slots.slot,Slots.base,b,
      Slots.lag,Digits.decoded Shadow.live]
    rfl
  refine ⟨d,?_⟩
  have l : 33<Slots.span p 57 := by rw [b];decide
  have a := (decode l (by decide : 5<8)).2.1
  rw [d] at a
  rw [path,a];decide

end Rule30.TrackLyric.West.Rapid.Sample
