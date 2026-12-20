import Rule30.SelectorWeightedMeasureOrbit

/-!
The count launcher uses one site per input. The other initial cells,
including the two infinite exteriors, do not depend on any letters.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

namespace Measure
open Quad.Pulse.Beat.Toggle (Shows trit)
open Field.Saturate
variable {v : List Bool}

def pin (n j : Nat) : Int := 47+9476*(↑n-↑j)

theorem vary (s : Tape) (b : Bool) (i : Nat) : image (stage b s) i=
    if i<9476 then if i=803 then b else image (stage false (fun _=>false)) i
    else image s (i-9476) := by
  simp only [stage,fast_draw,pictureBank,Bool.not_not]
  by_cases l : i<178
  · simp only [if_pos l,if_pos (show i<9476 by omega),if_neg (show i≠803 by omega)]
  by_cases h : i-178<152*4
  · simp only [if_neg l,if_pos h,if_pos (show i<9476 by omega),if_neg (show i≠803 by omega)]
  by_cases u : i-178-152*4<178
  · simp only [if_neg l,if_neg h,if_pos u,if_pos (show i<9476 by omega),
      show i-178-152*4=17 ↔ i=803 by omega]
    split <;> rfl
  simp only [if_neg l,if_neg h,if_neg u,if_neg (show i≠803 by omega),
    show i-178-152*4-178<152*56 ↔ i<9476 by omega,
    show i-178-152*4-178-152*56=i-9476 by omega]
  split <;> rfl

theorem read (v : List Bool) (s : Tape) (l : j<v.length) :
    image (bundle v s) (803+9476*j)=v[j] := by
  induction v generalizing j with
  | nil => simp at l
  | cons b v ih =>
    cases j with
    | zero => rw [bundle,vary,if_pos (by decide),if_pos (by decide)];rfl
    | succ j =>
      rw [bundle,vary,if_neg (by omega),show 803+9476*(j+1)-9476=803+9476*j by omega,
        List.getElem_cons_succ]
      exact ih (by simpa using l)

theorem unchanged {u : List Bool} (s : Tape) (eq : v.length=u.length)
    (skip : ∀j<v.length,i≠803+9476*j) : image (bundle v s) i=image (bundle u s) i := by
  induction v generalizing u i with
  | nil => cases u with
    | nil => rfl
    | cons => simp at eq
  | cons b v ih =>
    cases u with
    | nil => simp at eq
    | cons c u =>
      rw [bundle,bundle,vary,vary (bundle u s) c]
      by_cases h : i<9476
      · have t : i≠803 := skip 0 (by simp)
        rw [if_pos h,if_pos h,if_neg t,if_neg t]
      rw [if_neg h,if_neg h]
      refine ih (by simpa using eq) ?_
      intro j l
      have q := skip (j+1) (by simpa using l)
      omega

theorem raw (v : List Bool) (l : j<v.length) : row v (pin v.length j)=v[j] := by
  rw [row,HiddenTile.Fir.view,RingScan.row,if_neg (by unfold pin length;omega),
    show (-(40-↑(length v.length)+pin v.length j)).toNat=168+(803+9476*j) by
      unfold pin length;omega]
  exact (congrFun (display _) _).trans (read v _ l)

theorem fixed {u : List Bool} (eq : v.length=u.length) (p : Int)
    (skip : ∀j<v.length,p≠pin v.length j) : row v p=row u p := by
  rw [row,row,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row,←eq]
  split
  · rfl
  let i := (-(40-↑(length v.length)+p)).toNat
  by_cases h : i<168
  · exact header _ _ h
  have t : i=168+(i-168) := by omega
  change steps (supply v) 8 i=steps (supply u) 8 i
  rw [t]
  refine (congrFun (display _) _).trans ((unchanged _ eq ?_).trans (congrFun (display _) _).symm)
  intro j l
  have d := skip j l
  unfold pin at d
  unfold i length at *
  omega

theorem positions (n i j : Nat) : pin n i=pin n j ↔ i=j := by
  unfold pin
  omega

end Measure
end Rule30.Selector.Weighted
