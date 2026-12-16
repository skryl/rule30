import Rule30.CopperFuseDrain

/-! None of the input words contains 0110. The late generation and
perpetually quiet cases inherit the two Flag continuations. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Flag (scan State endState scanned)
open Flag.State

set_option maxRecDepth 3000 in
theorem codeClean (b : Bool) : scan init (initial b)=one := by
  cases b <;> decide +kernel

variable (n : Nat) (a b : Bool)

theorem inputClean : scan init (input n a b)=one := by
  rw [input,stem,scanned,scanned,scanned,codeClean,Flag.steady one emit (by rfl),
    show scan one pad=one from rfl]
  cases a
  · rfl
  rw [show extension n true=Flag.jump++rep blank (n+2) from rfl,scanned,
    show scan one Flag.jump=one from rfl,Flag.steady one blank (by rfl)]

theorem noInput : ¬carries (input n a b) := Flag.clean (by rw [inputClean];decide)

theorem beforeStage (i : Nat) (u : i≤stage n) : ¬detected (current n a true i) := by
  have l : stage n≤(input n a true).length := by rw [lengthInput];omega
  have e : (current n a true (stage n)).tape=
      (input n a true).drop (stage n)++Flag.made (n+2) := by
    rw [written,right]
    have g : (input n a true).drop (stage n)=extension n a := by
      rw [input,←lengthStem,List.drop_left]
    rw [g];rfl
  refine Flag.noCopy (CTS.initial program (input n a true)) (stage n) l
    (Flag.made (n+2)) e ?_ i u
  change scan init (input n a true++Flag.made (n+2))≠bad
  rw [scanned,inputClean,Flag.made,scanned,show scan one lead=one from rfl,Flag.scanData]
  unfold endState;split <;> decide

theorem continuing (i : Nat) :
    ¬CTS.halted (current n true true i) ∧ ¬detected (current n true true i) := by
  by_cases g : i<stage n
  · exact ⟨Flag.survives (CTS.initial program (input n true true)) _ (by
      change i<(input n true true).length;rw [lengthInput];omega),
      beforeStage _ _ _ (by omega)⟩
  rw [show i=stage n+(i-stage n) by omega,linked]
  exact Flag.liveLong _ _

theorem newRight :
    detected (current n false true (stage n+3)) ∧
    ∀i<stage n+3, ¬detected (current n false true i) := by
  constructor
  · rw [linked];exact (Flag.firstGeneration _).1
  intro i l
  by_cases g : i≤stage n
  · exact beforeStage _ _ _ g
  rw [show i=stage n+(i-stage n) by omega,linked]
  exact (Flag.firstGeneration _).2 _ (by omega)

end Rule30.Copper.Fuse
