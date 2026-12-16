import Rule30.PentaTernWest

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

theorem allBlocks (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) (east : Row) :
    Returns (west p S s east) := by
  intro k t h
  have r := wide p S (k+1)
  have l : k<ticks p S*(k+1) := r
  rw [holdsAgree p S s east (Nat.le_of_lt l)] at h
  rw [lampAgree p S s east l,pinAgree p S s east l,holdsAgree p S s east r]
  exact presetReturns _ _ k t h

theorem past (h : Covers S) (p : Program Q) (s : Two.Config Q) (east : Row)
    (j : Nat) : feed p S s (west p S s east) j=feed p S s (prepared p S s (j+1) east) j := by
  by_cases l : j<(start s).length
  · rw [feed,dif_pos l,feed,dif_pos l]
  let d := (start s).length
  let k := (j-d)/3
  let i := (j-d)%3
  have z : i<3 := by omega
  have e : j=d+3*k+i := by omega
  funext a
  have b := causality h p s k i z a 0
  rw [Nat.add_zero] at b
  rw [e,delayed _ _ _ _ k i z a,delayed _ _ _ _ k i z a]
  apply lampAgree
  rw [Nat.mul_succ]
  exact Nat.lt_of_lt_of_le b (Nat.le_add_right _ _)


/-- Every visit on ONE orbit. The western tape is infinite and encodes
the future command stream, so this is not the required periodic encoding. -/
theorem installed (h : Covers S) (p : Program Q) (s : Two.Config Q) (east : Row) :
    Mount p S s (west p S s east) := by
  constructor
  · rw [holdsAgree p S s east (n:=0) (Nat.zero_le _)]
    exact presetStart _ _
  · exact allBlocks p S s east
  intro j i l
  have r : ticks p S*j+i<ticks p S*(j+1) := by
    rw [Nat.mul_succ]
    rw [size] at l
    omega
  rw [past h,pinAgree p S s east r]
  exact provision h p s _ east j (by omega) _ l

open DoubleRelay.Bobbin

theorem unrestricted (p : Two.CM.Table) (σ : Two.CM.State) (east : Row) :
    (∃j,pulse Universal.program (alphabet Universal.size)
       (west Universal.program (alphabet Universal.size) (Triad.instanceFor p σ) east) j=true)
        ↔ Two.CM.Terminates p σ :=
  moving p σ (installed (all _) _ _ east)


end Rule30.Penta.Tern
