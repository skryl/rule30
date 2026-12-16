import Rule30.CyclicScanChimeForkCheck

/-! On a surplus the same edit seals the western stripe through site −4. No input from farther east can undo it. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

theorem clamped (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k<w.count true) :
    let a := stop k w.length
    run x (a+3) (-6)=true ∧
    (∀t, t<24 → fork x a (a+t) (-4)=(0x859ec6:Nat).testBit t) ∧
    (∀t, 23≤t → fork x a (a+t) (-4)=true) := by
  let a := stop k w.length
  have g := combine e l (by omega) (Difference.overshoot e h)
  refine ⟨(gateRead (by decide) g).trans closedCheck.1,?_,?_⟩
  · intro t ht
    exact (trace g (by omega) (by omega)).trans (closedCheck.2.1 ⟨t,ht⟩)
  let y := fork x a (a+3)
  have w0 : ∀i : Int, i≤ -22 → run y 0 i=decide (i%2=0) := by
    intro i hi
    rw [run,show y=edit (run x (a+3)) (-6) by unfold y fork;rw [splice.same],edit,if_neg (by omega)]
    exact Difference.persistent (a:= -22) (by decide)
      (Difference.initialStripe e l (by omega)) 3 i hi
  have w1 : ∀i : Int, i≤ -4 → run y 20 i=decide (i%2=0) := by
    intro i hi
    by_cases u : i≤ -22
    · exact Difference.persistent (a:= -22) (by decide) w0 20 i u
    have z := Difference.history (change g) 20 (23+i).toNat (by omega)
    rw [frame,show (-43:Int)+↑(23+i).toNat+↑(20:Nat)=i by omega] at z
    have c := closedCheck.2.2 ⟨(23+i).toNat,by omega⟩
    dsimp only at c
    simp only [show ((23+i).toNat%2=1)↔(i%2=0) by omega] at c
    exact z.trans c
  intro t ht
  have q := Difference.persistent (a:= -4) (by decide) w1 (t-23) (-4) (by decide)
  rw [show a+t=a+3+(20+(t-23)) by omega,fork,splice.after]
  exact q

end Rule30.CyclicScan.Chime
