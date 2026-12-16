import Rule30.PentaTriggerGenerated
import Rule30.PentaVisits

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

variable {p c : CTS.Program} {z : Word} {t : Nat}
open Observer (clock opened headDate headSite)

theorem nonempty (g : line (Binary.source P) z (Binary.stamp P z n)≠[]) :
    n≤Binary.stamp P z n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Binary.stamp] at g ⊢
    have e : line (Binary.source P) z (Binary.stamp P z k)≠[] :=
      fun h => g (Binary.blank _ _ _ _ h)
    have a := List.length_pos_iff.mpr e
    have b := ih e
    omega

theorem steps (c p : CTS.Program) (z : Word) (n : Nat) :
    n<headDate c p z n := by
  have a : n≤opened c p z n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (Observer.later ..)
  have f := Observer.late c p z n 0
  have r := (Observer.order c p z n).1
  omega

theorem bound (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    n+1≤date P u v q k (n+1) := by
  apply nonempty
  obtain ⟨r,e⟩ := written P u v q k n a
  rw [←date,e];simp

theorem read (c : CTS.Program) (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    let z := input q u v k
    let t := date P u v q k (n+1)
    let p := Binary.source P
    n+1<headDate c p z t ∧
    run (Observer.row c z) (headDate c p z t) (headSite c p z t)=q := by
  dsimp only
  refine ⟨Nat.lt_of_le_of_lt (bound _ _ _ _ _ _ a) (steps ..),?_⟩
  obtain ⟨r,e⟩ := written P u v q k n a
  apply Bool.eq_iff_iff.mpr
  rw [←Observer.bit,Observer.actualHead,e]
  simp

end Rule30.Penta.Trigger
