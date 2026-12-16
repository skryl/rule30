import Rule30.MovingReelGaugeRail

/-!
At every contact, site 9 is the retained register, site 5 the new
bit and the next site 9 their OR. The unread suffix is restored on
every return, including a return to a previously written marker.
-/
namespace Rule30.MovingReel.Gauge
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Cancel.Feedback.Cascade (Low Stamp Mount pull splice)
open HiddenTile.Ivy.Fifo (Word)
open Center.Reverse (word short)

def At (z : Row) (a : Bool) (u : Word) :=
  if a then Low z (seed u) ∧ Shield z else z=seed u

variable {z : Row} {u : Word} {a b : Bool} {k : Nat}

theorem bare (b : Bool) (u : Word) : Mount (wire b) (seed u) (wire b) (seed (b::u)) 143 := by
  refine ⟨fun _ _=>rfl,?_,fun _ _ _ _=>rfl⟩
  intro j l
  exact (pull (wire b) 143 (seed u)).2 0 (Nat.zero_le _) _ (by omega)

theorem At.west (h : At z a u) : Low z (seed u) := by
  cases a
  · rw [show z=seed u from h];exact fun _ _=>rfl
  exact (show Low z (seed u) ∧ Shield z from h).1

theorem At.active (h : At z true u) : Shield z := (show Low z (seed u) ∧ Shield z from h).2

theorem At.marker (h : At z a u) : z 9=a := by
  cases a
  · rw [show z=seed u from h,clear u _ (by decide),base,periodic];decide +kernel
  have f := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 6).testBit v.val=true →
    v.val.testBit 3=true) ⟨word z 6 9,short ..⟩ h.active
  dsimp only at f
  rw [Center.word_bit z 6 (by decide)] at f
  exact f

theorem At.waiting (h : At z a (b::u)) (l : k≤143) : ¬lit (run z k) := by
  have g (j : Int) (lo : -2≤j) (hi : j<6) : run z k j=run (wire b) k j := by
    cases a
    · rw [show z=seed _ from h]
      exact (bare b u).above (by omega)
    exact ((mounted (b:=b) (y:=seed u) h.west h.active).above (by omega)).trans
      (aligned h.active l b _ hi)
  rw [lit,g _ (by decide) (by decide),g _ (by decide) (by decide),
    g _ (by decide) (by decide),g _ (by decide) (by decide)]
  exact idle l b

theorem At.input (h : At z a (b::u)) : run z 132 5=b := by
  have g : run z 132 5=run (wire b) 132 5 := by
    cases a
    · rw [show z=seed _ from h];exact (bare b u).above (by decide)
    exact ((mounted (b:=b) (y:=seed u) h.west h.active).above (by decide)).trans
      (aligned h.active (show 132≤143 by decide) b _ (by decide))
  rw [g]
  cases b
  · rw [wire,if_neg (by decide),phase];decide +kernel
  rw [wire,if_pos rfl,Cancel.Feedback.Cascade.reference,←run_add,
    show 314+132=Cancel.Feedback.visit 0 2+0 by decide,
    (Cancel.Feedback.ends _ _ (by decide)).1,lowSignal]
  decide +kernel

theorem At.next (h : At z a (b::u)) : At (run z 143) (a || b) u := by
  have tail (x : Row) (m : Mount (wire b) (seed u) x z 143) :
      Low (run z 143) (seed u) := by
    apply m.endLow
    intro j l w
    rw [clear u j l,returns b _ w]
  cases a
  · have f : Mount (wire b) (seed u) (wire b) z 143 := by rw [show z=seed _ from h];exact bare _ _
    cases b
    · change run z 143=seed u
      funext j
      by_cases w : j<6
      · exact tail _ f _ w
      rw [f.above (by omega),blankReturn,clear u _ (by omega)]
    refine ⟨tail _ f,?_⟩
    rw [Shield,f.sameStamp (Nat.le_refl 143) _,pulseReturn,Stamp]
    decide +kernel
  have f := mounted (b:=b) (y:=seed u) h.west h.active
  refine ⟨tail _ f,?_⟩
  rw [Shield,f.sameStamp (Nat.le_refl 143) _]
  exact restored h.active b

end Rule30.MovingReel.Gauge
