import Rule30.BobbinLogicTailPrimeFingerProgram

/-! The differing 34-ray component occurs once at positive polarity. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Finger
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

open Switch (load_append load_early load_late zero)

def before := X ++ X ++ X ++ Switch.switch false ++ X ++ switch true ++ front
def after := rear ++ X ++ Switch.switch true

theorem shape (b : Bool) : block b=before++(bit b++after) := by
  simp only [block,program,List.flatMap_cons,List.flatMap_nil,word,before,after,
    switch,slots,List.append_nil,List.append_assoc]

theorem widths : span before=6548 ∧ span after=3004 := by
  have hx : span X=690 := rfl
  simp only [before,after,span_append,hx,span_front,span_rear,span_switch,Switch.span_switch]
  decide

theorem pair (b : Bool) (s : Tape) (i : Nat) (l : i<9586) :
    Switch.load (block b) s i=if i=6555 then b else Switch.load (block false) zero i := by
  obtain ⟨x,y⟩ := widths
  simp only [shape,load_append]
  by_cases h : i<6548
  · rw [if_neg (by omega)]
    exact load_early _ _ _ i (by omega)
  rw [load_late before _ i (by omega),load_late before _ i (by omega),x,bit,bit]
  by_cases g : i-6548<34
  · rw [Switch.single (!b) _ _ g,Switch.single (!false) (Switch.load after zero) _ g,Bool.not_not]
    by_cases a : i=6555
    · subst i; rfl
    · rw [if_neg a,if_neg (by omega),if_neg (by omega)]
  rw [load_late (Switch.bit _) _ _ (by rw [Switch.span_bit];omega),
    load_late (Switch.bit _) _ _ (by rw [Switch.span_bit];omega),Switch.span_bit,
    Switch.span_bit,if_neg (by omega)]
  exact load_early _ _ _ _ (by omega)

end Field.Pair.Prime.Finger
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
