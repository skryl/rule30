import Rule30.TagRelayApexConjoinFlip

/-! A single raw observation of the output. One western preload is
used for all four inputs, with no interventions before observation.
The comparison run separately flips the live command-eight head. -/
namespace Rule30.TagRelay.Apex.Conjoin
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)

theorem mark {x : Row} {s : Role} (g : Prepared x s) (n : Nat) :
    run x (clock n+2115) (-884)=true ↔ queue s n=[] := by
  have v : ∀r,Echo.Audible (program r) := fun r => Echo.landing (key (slot r)) _
  change run x (Echo.sample program n) sensor=true ↔ _
  rw [Echo.mark v g,decide_eq_true_eq,correct,position,empty,identity]

theorem conjunction (east : Row) (a b : Bool) :
    run (board east a b) 376109 (-884)=(a && b) := by
  have v := mark (armed east a b) 22
  rw [queue,literal,and_iff,←run_add] at v
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  exact v.trans (by simp)

theorem altered (east : Row) (b : Bool) :
    let y := board east true b
    run y 152498 165=b ∧
    run (Recurrent.toggle (run y 152498) 165) 223611 (-884)=(!b) := by
  have g : Prepared (run (board east true b) 234) (Flip.seed b) := armed _ _ _
  have u := Flip.head g
  rw [←run_add] at u
  have v := mark (Flip.restored g) 12
  rw [←queue_later,queue,Flip.seed,literal,and_iff,Flip.resume,Flip.edit,←run_add,←run_add] at v
  refine ⟨u,Bool.eq_iff_iff.mpr ?_⟩
  exact v.trans (by simp)

theorem encoded_and : ∃e : Encoding,∀a b : Bool,
    (∀j,(e.row [a,b] j≠e.row [false,false] j ↔ j=110 ∧ a=true ∨ j=111 ∧ b=true)) ∧
    run (e.row [a,b]) 376109 (-884)=(a && b) ∧
    ∀n,read (run (e.row [a,b]) 234) n=line source (pair a b) n := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun a b => ?_⟩
  rw [h,h,input,input]
  refine ⟨fun j => ?_,conjunction _ _ _,(live _ _ _).1⟩
  rw [single]
  simp

end Rule30.TagRelay.Apex.Conjoin
