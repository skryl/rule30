import Rule30.MovingReelNinePatch

/-!
All three requested raw heads on one fixed pin, with agreement
at every index, including after the source has stopped. All
binary timing words of an admissible width are allowed.
-/
namespace Rule30.MovingReel.Nine
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open DoubleRelay.Bobbin.Track (High boundary)
open DoubleRelay.Bobbin.Track.Stride (date)
open DoubleRelay.Bobbin.Track.Nine
  (Layout P index raw decision recordAt controlAt supply spread program)

variable {e u w : Word} {m i t : Nat} {b : Bool}

theorem rawPin (h : Layout w b e m) (i : Nat) (l : t<3) :
    atPin (board b e m) i t=true ↔ High (boundary P w) (date P w i+10*t) := by
  have d : DoubleRelay.Bobbin.Track.Nine.Sample (10*t) := by
    unfold DoubleRelay.Bobbin.Track.Nine.Sample;omega
  exact (requested b e m i l).trans (raw h d).symm

theorem bitAt (h : Layout w b e m) (l : i<e.length) :
    w[4+4*i]?=some (letters (board b e m) (cost (e.take i))) := by
  have q := (input b (e.take i) e[i] (e.drop (i+1)) m).1
  rw [←List.drop_eq_getElem_cons l,List.take_append_drop] at q
  rw [recordAt h l,q,List.getElem?_eq_getElem l]

theorem fate (b : Bool) (e : Word) (m : Nat) :
    detector.eventually (board b e m) ↔ b=false := by
  constructor
  · rintro ⟨t,g⟩
    exact ((exactTime _ _ _ _).mp ((fires _).mp g)).1
  intro d
  exact ⟨_,(fires _).mpr ((exactTime _ _ _ _).mpr ⟨d,rfl⟩)⟩

theorem linked (h : Layout w b e m) :
    detector.eventually (board b e m) ↔ Halts CTS.next CTS.halted (boundary P w) :=
  (fate _ _ _).trans (decision h).symm

theorem causal (h : Layout w false e m) (l : t<3) :
    let i := index e m
    let z := board false e m
    High (boundary P w) (date P w i+10*t) ∧ atPin z i t=true ∧
    first z (88*i+22) ∧
      ∀k,t+k≤22 → ¬lit (run (edit (run z (88*i)) t) k) := by
  have d := (requested false e m (index e m) l).mpr ⟨rfl,rfl⟩
  refine ⟨(rawPin h _ l).mp d,d,⟨(exactTime _ _ _ _).mpr ⟨rfl,rfl⟩,?_⟩,
    fun _ p=>changed _ _ l p⟩
  intro k r
  rw [exactTime];omega

theorem family (j : Nat) : ∃m,∀e : Word,e.length=j → ∀b : Bool,
    let w := spread (program b e m)
    let z := board b e m
    Layout w b e m ∧ w[2]?=some b ∧
    (∀k<e.length,w[4+4*k]?=some (letters z (cost (e.take k)))) ∧
    (∀i,∀k<3,atPin z i k=true ↔ High (boundary P w) (date P w i+10*k)) ∧
    (detector.eventually z ↔ Halts CTS.next CTS.halted (boundary P w)) := by
  obtain ⟨m,g⟩ := supply j
  refine ⟨m,fun e l b=>?_⟩
  have h := g e l b
  exact ⟨h,controlAt h,fun _ p=>bitAt h p,fun _ _ p=>rawPin h _ p,linked h⟩

end Rule30.MovingReel.Nine
