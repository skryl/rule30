import Rule30.CopperFuseSimulation

/-! A raw Rule 30 wire computes the NAND of the two generated head symbols.
The fixed detector is exact for eventual 0110 and exhaustion on these
four input families. The physical contact is still scheduled by size. -/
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
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open Queue.Binary (parse Move)
open Flag (Reads Contains shape decoded)
set_option maxRecDepth 4096
variable (n : Nat) (a b : Bool)

theorem decision :
    let c := sender n a b
    let t := span (setup n)
    let x := encoding.row (input n a b)
    (∃v,parse c 18 (c.row (epoch n b)) (count n) (a::b::v)=true) ∧
    c.tap (count n+1)+↑(travel n b)=31 ∧
    run x t 31=a ∧ run x t 29=(!b) ∧
    run x (t+2) 29=(!(a && b)) ∧
    (run x (t+2) 29=true ↔ Contains c (c.row (epoch n b))) ∧
    (detector.fires (run x (t+74)) ↔ run x (t+2) 29=true) ∧
    ∀j<t+74, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  have h := received (setup n) a b (thick n)
  have g := joint n a b
  have u : (!(a && b))=true ↔ (a && b)=false := by cases a <;> cases b <;> decide
  refine ⟨g.2.2.1,address _ _ _,h.1,h.2,wire _ _ _ (thick n),?_,?_,?_⟩
  · rw [wire _ _ _ (thick n),g.2.2.2,active,u]
  · rw [wire _ _ _ (thick n),u]
    exact ⟨fun r => (response _ _ _ (thick n)).mp ⟨_,r⟩,fun r => (ringing _ _ _ (thick n) r).1⟩
  intro j l r
  exact (ringing _ _ _ (thick n) ((response _ _ _ (thick n)).mp ⟨_,r⟩)).2 j l r

theorem exactSignal :
    let x := encoding.row (input n a b)
    (detector.eventually x ↔ Halts CTS.next detected (CTS.initial program (input n a b))) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (CTS.initial program (input n a b))) ∧
    (detector.eventually x ↔ active a b) := by
  have z := (simulation.correct (begins n a b)).symm
  obtain ⟨s,t⟩ := outcome n a b
  exact ⟨z,(z.trans t).trans s.symm,z.trans t⟩

theorem never (t : Nat) :
    ¬detector.fires (run (encoding.row (input n true true)) t) := by
  rw [installed]
  exact forever _ (thick n) _

theorem diagnostic (u v : Bool) :
    let t := span (setup n)
    let y := retarget (run (encoding.row (input n a b)) t) u v
    (u≠a → ∀k w, ¬parse (sender n a b) 18 (fun j => y (j+↑(travel n b))) k (a::w)=true) ∧
    ∀j≤74, detector.fires (run y j) ↔ j=74 ∧ active u v := by
  dsimp only
  rw [installed]
  refine ⟨?_,retrigger _ _ _ (thick n) _ _⟩
  intro h
  rw [show u=(!a) by cases a <;> cases u <;> simp_all]
  exact erased n a b v

theorem beforeNext : report (setup n)<time n a b (count n+1) := by
  have e : strobe n a b (count n)<strobe n a b (count n+1) :=
    Queue.Binary.earlier (literalTable n a b) rfl (lives n a b (count n) (Or.inr (Nat.le_refl _)))
      (Nat.lt_succ_self _)
  rw [common] at e
  have g := Nat.mul_le_mul_left (stride n b)
    (show epoch n b+1≤strobe n a b (count n+1) from e)
  rw [Nat.mul_add,Nat.mul_one] at g
  have h := positive n b
  have l : 128≤stride n b := by unfold stride at *;omega
  rw [report,←sync n b,travel,time,if_neg (by omega)]
  omega

end Rule30.Copper.Fuse
