import Rule30.PentaTollEastStrikeGridFifoCadencePathReport

/-! A low in an even header position bounds the register width from
above. Such a low can always be obtained arbitrarily late, whether or
not the input is known. The extra residue requirement leaves room for
clock marks and moving queries on separate ticks. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200

theorem widthBound (z : Nat) : z<2^(Script.Boot.digits z).length := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    rw [Script.Boot.digits]
    split
    · subst z;decide
    rw [List.length_append,List.length_singleton,Nat.pow_succ]
    have := ih (z/2) (by omega)
    omega

theorem flag (w : Word) (i : Nat) (l : i<w.length) :
    (Script.Boot.field w [])[2*i]?=some true := by
  induction w generalizing i with
  | nil => simp at l
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.length_cons] at l
      rw [Script.Boot.field,show 2*(i+1)=2*i+1+1 by omega,
        List.getElem?_cons_succ,List.getElem?_cons_succ,ih i (by omega)]

theorem tail (u : Word) (i : Int) (h : 8+↑u.length≤i) :
    (install gate 0 7).row u i=false := by
  rw [east fixed _ _ (by omega),List.getElem?_eq_none (by omega)]
  rfl

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem upper (i : Nat) (l : recording p s (6*i)=false) : Universal.number p s<2^i := by
  apply Nat.lt_of_lt_of_le (widthBound _)
  apply Nat.pow_le_pow_right (by decide)
  apply Classical.byContradiction
  intro h
  have b : 2*i<(Overlay.start p s).length := by
    rw [Overlay.start,Overlay.code,Script.Boot.field_length]
    omega
  have e := opening p s (2*i) b
  have y : (Overlay.start p s)[2*i]?=some true := flag _ i (by omega)
  rw [List.getElem?_eq_getElem b] at y
  rw [show 3*(2*i)=6*i by omega,l,Option.some.inj y] at e
  contradiction

theorem lateLow (cut : Nat) :
    ∃i,cut≤6*i ∧ 6*i%7=3 ∧ recording p s (6*i)=false := by
  let u := field p s++payload Track.Latch.Fixed.P (word p s)
  let i := 7*(cut+u.length)+4
  have f : u.length≤cell (2*i) := by
    have h := growing (show i+1≤2*i by unfold i;omega)
    have := gap i
    unfold i at *
    omega
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  dsimp only [recording,trace,machine,Overlay.packedBoard,Overlay.mounted]
  rw [show 6*i=3*(2*i) by omega,header,isolated]
  · exact tail u _ (by omega)
  intros
  exact tail u _ (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
