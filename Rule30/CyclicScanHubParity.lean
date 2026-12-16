import Rule30.CyclicScanHubRewrite
import Rule30.CyclicScanHubPeriod

/-! The literal (0,10) cyclic tag computation on arbitrary pairs a0 and
a final 01. Each high appends a zero. The actual phase after each prefix
is the running Duet bit. The last generated 10 halts in just one phase. -/
namespace Rule30.CyclicScan.Hub
open Choice (move atPhase Stops)
set_option Elab.async false

namespace Parity

abbrev Word := List Bool
def input (d : Bool) (w : Word) := (d::w).flatMap Choice.pair++[false,true]
abbrev start (d : Bool) (w : Word) := CTS.initial Choice.program (input d w)
def generated (d : Bool) (w : Word) := (d::w).flatMap Choice.lead++[true,false]

theorem pass (d : Bool) (w : Word) :
    move (start d w) (input d w).length=atPhase false (generated d w) := by
  have h (a : Bool) (v : Word) :
      move (atPhase false (Choice.pair a++v)) (Choice.pair a).length=
        atPhase false (v++Choice.lead a) := by
    cases a <;> simp [move,iterateSource,atPhase,CTS.next,Choice.program,Choice.pair,
      Choice.lead,List.append_assoc]
  change move (atPhase false ((d::w).flatMap Choice.pair++[false,true])) _=_
  rw [input,List.length_append,Choice.add,Choice.sweep h]
  simp [move,iterateSource,atPhase,CTS.next,Choice.program,generated,List.append_assoc]

theorem consume (p : Bool) (w y : Word) :
    move (atPhase p (w.flatMap Choice.lead++y)) (w.flatMap Choice.lead).length=
      atPhase (Duet.fold w p) y := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases a
    · simpa [Duet.fold,Choice.lead] using ih p
    change move (CTS.next (atPhase p (false::(w.flatMap Choice.lead++y))))
      (w.flatMap Choice.lead).length=_
    rw [Choice.skip,Duet.fold,Bool.xor_true,ih]

theorem partialRun (d : Bool) (u v : Word) :
    move (atPhase false (generated d (u++v))) ((d::u).flatMap Choice.lead).length=
      atPhase (Duet.fold u d) (v.flatMap Choice.lead++[true,false]) := by
  have h := consume false (d::u) (v.flatMap Choice.lead++[true,false])
  rw [Duet.fold,Bool.false_xor] at h
  rw [generated,show d::(u++v)=(d::u)++v by rfl,List.flatMap_append,List.append_assoc]
  exact h

theorem sentinel (p : Bool) : Stops (atPhase p [true,false]) ↔ p=false := by
  cases p
  · exact iff_of_true ⟨3,rfl⟩ rfl
  have h := Choice.periodic [true]
  exact iff_of_false (mt h.mp (by decide)) (by decide)

theorem stops (d : Bool) (w : Word) : Stops (start d w) ↔ Duet.fold w d=false := by
  rw [Choice.shift _ (input d w).length,pass,
    Choice.shift _ ((d::w).flatMap Choice.lead).length]
  have h := partialRun d w []
  rw [List.append_nil] at h
  rw [h]
  exact sentinel _

end Parity

end Rule30.CyclicScan.Hub
