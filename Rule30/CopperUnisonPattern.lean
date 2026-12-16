import Rule30.CopperUnisonSource

/-! The control has no two highs ten apart. In the other execution, after the first sixteen commands, triple starts occur precisely every forty commands. -/
namespace Rule30.Copper.Unison
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

set_option maxHeartbeats 4000000 in
private theorem measured :
    ∀j : Fin 48,(spec false (2+j.val)).tape.head?=some true ↔
      j.val=2 ∨ j.val=18 ∨ j.val=30 ∨ j.val=38 := by decide +kernel

variable (P : Word)

theorem quietHigh (j : Nat) :
    High (root P false) (2+j) ↔ j%48=2 ∨ j%48=18 ∨ j%48=30 ∨ j%48=38 := by
  have h : High (root P false) (2+j) ↔ High (root P false) (2+j%48) := by
    unfold High
    have a := negative P (j/48)
    unfold root
    unfold now state at a
    conv => lhs;rw [show 2+j=2+48*(j/48)+j%48 by omega,plus,a,←plus]
  rw [h]
  change (now P false (2+j%48)).tape.head?=some true ↔ _
  rw [same _ _ _ (by simp; omega)]
  exact measured ⟨j%48,by omega⟩

theorem quiet (i : Nat) : ¬Triple (root P false) i := by
  rintro ⟨a,b,_⟩
  by_cases g : i<2
  · rw [show i+10=2+(i+8) by omega,quietHigh] at b
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  rw [quietHigh] at a
  rw [Nat.add_assoc,quietHigh] at b
  omega

theorem signature (j : Nat) :
    Triple (root P true) (16+j) ↔ j%40=0 := by
  have h : iterateSource CTS.next (root P true) 16=Track.Latch.seed P := begins P
  rw [Triple,High,High,High,Nat.add_assoc,Nat.add_assoc 16 j 20,
    plus,plus _ 16 (j+10),plus _ 16 (j+20),h]
  exact Track.Latch.triple_iff P _

theorem recurring (b : Bool) :
    (∃i,∀j,Triple (root P b) (i+j) ↔ j%40=0) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨_,h⟩ => quiet P _ ((h 0).mpr rfl)) (by decide)
  exact iff_of_true ⟨16,signature P⟩ rfl

theorem existsTriple (b : Bool) :
    (∃i,Triple (root P b) i) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨_,h⟩ => quiet P _ h) (by decide)
  exact iff_of_true ⟨_,(signature P 0).mpr rfl⟩ rfl

variable (n : Nat)

theorem highAt (j : Nat) :
    now P true (K n+j)=iterateSource CTS.next (Track.Latch.seed P) (10+j) := by
  have a : iterateSource CTS.next (root P true) (16+40*turns n)=Track.Latch.seed P :=
    positive P (turns n)
  change iterateSource CTS.next (root P true) _=_
  rw [show K n+j=16+40*turns n+(10+j) by unfold K turns;omega,plus,a]

theorem shadow (j : Nat) : now P false (K n+j)=now P false (26+j) := by
  have h := negative P (5*(n+1))
  unfold now state at h ⊢
  rw [show K n+j=2+48*(5*(n+1))+(24+j) by unfold K;omega,plus,h,←plus,
    show 2+(24+j)=26+j by omega]

theorem liveBit (b : Bool) :
    (now P b (K n)).tape=if b then true::List.replicate 9 false else low := by
  cases b
  · exact (congrArg CTS.Config.tape (shadow P n 0)).trans (lowAt P)
  have z := Chant.center P 0
  rw [Chant.K,Chant.stage] at z
  exact (congrArg CTS.Config.tape (highAt P n 0)).trans z

end Rule30.Copper.Unison
