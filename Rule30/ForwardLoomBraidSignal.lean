import Rule30.ForwardLoomBraidHandoff

/-! The returned bit selects an actual stationary writer and a marked
cyclic tag source. Two consecutive lows at site zero give the complete
physical alarm. The source predicate here is issue of 11. -/
namespace Rule30.ForwardLoom.Braid.Bridge
open Seam Watched.Control

variable (f : Key) (a b flip : Bool) (w : Word)

theorem resumed :
    Dated (writer f a b flip w) (Rejoin.verdict (result f a b flip) w) :=
  comparable (target f a b flip)

theorem sent :
    Dated (writer f a b false w) (Rejoin.verdict (evaluate f a b) w) := by
  simpa [result] using resumed f a b false w

theorem pulses (j : Nat) (u : j<30) : beat (seed f a b w) j=true := by
  by_cases e : j<6
  · exact Rejoin.high (launch f a b) (landing f w) _ (by rw [firstSize];omega)
  rw [beat,show 2*j+1=12+(2*(j-6)+1) by omega,run_add,(before _ _ _ _).eq]
  exact Rejoin.high (contact f a b false) (tape (script w)) (j-6) (by rw [lastSize];omega)

theorem continuing (j : Nat) :
    beat (seed f a b w) (30+j)=beat (writer f a b false w) j := by
  rw [beat,show 2*(30+j)+1=60+(2*j+1) by omega,run_add,(handoff _ _ _ _).eq]
  rfl

theorem quiet (e : Rejoin.verdict (evaluate f a b) w=none) :
    ¬doubleLow (seed f a b w) ∧ ∀j,beat (seed f a b w) j=true := by
  have g := sent f a b w
  rw [e,Dated] at g
  refine ⟨(handoff _ _ _ _).quiet g.2.2,?_⟩
  intro j
  by_cases l : j<30
  · exact pulses _ _ _ _ j l
  rw [show j=30+(j-30) by omega,continuing]
  exact g.2.1 _

theorem loud {i : Nat} (e : Rejoin.verdict (evaluate f a b) w=some i) :
    firstGap (seed f a b w) (60+date i) ∧
      Missing (seed f a b w) (30+(10*i+10)) ∧
      flag (run (seed f a b w) (60+date i))=[true,true] := by
  have g := sent f a b w
  rw [e,Dated] at g
  refine ⟨(handoff _ _ _ _).loud g.2.2,⟨(continuing _ _ _ _ _).trans g.2.1.1,?_⟩,?_⟩
  · intro j u
    by_cases l : j<30
    · exact pulses _ _ _ _ j l
    rw [show j=30+(j-30) by omega,continuing]
    exact g.2.1.2 _ (by omega)
  rw [run_add,(handoff _ _ _ _).eq]
  exact g.1.2

theorem exact :
    Halts CTS.next marked (Rejoin.source (evaluate f a b) w) ↔ doubleLow ((code f a b).row w) := by
  rw [installed,Rejoin.mark]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,(loud _ _ _ _ e).1.1⟩
  intro g
  cases e : Rejoin.verdict (evaluate f a b) w with
  | none => exact False.elim ((quiet _ _ _ _ e).1 g)
  | some i => exact ⟨i,rfl⟩

theorem changed :
    Halts CTS.next marked (Rejoin.source (!(evaluate f a b)) w) ↔
      doubleLow (Recall.reverseAt (run (seed f a b w) 12) 20) := by
  rw [switch,Rejoin.mark]
  have g := resumed f a b true w
  rw [result,Bool.xor_true] at g
  constructor
  · rintro ⟨i,e⟩
    rw [e,Dated] at g
    exact ⟨_,((after _ _ _ _ _).loud g.2.2).1⟩
  intro z
  cases e : Rejoin.verdict (!(evaluate f a b)) w with
  | none =>
    rw [e,Dated] at g
    exact False.elim ((after _ _ _ _ _).quiet g.2.2 z)
  | some i => exact ⟨i,rfl⟩

end Rule30.ForwardLoom.Braid.Bridge
