import Rule30.ForwardLoomBraidEchoReturn

/-! A receiver reached by ordinary evolution or by the diagnostic
one-cell variations. No input-specific event is supplied to the alarm. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Seam Watched.Control

def selected (a b s : Bool) := value a b || s

variable (a b s u v p : Bool) (w : Word)

theorem arrived : Recall.Travel (seed a b s w) 120 (writer a b s false false false w) :=
  ((stage1 a b s w).join (stage2 a b s false w)).join (stage3 a b s false false false w)

theorem resumed :
    Dated (writer a b s u v p w) (Rejoin.verdict (answer a b s u v p) w) :=
  comparable (finalState _ _ _ _ _ _)

theorem sent :
    Dated (writer a b s false false false w) (Rejoin.verdict (selected a b s) w) := by
  simpa [answer,old,selected] using resumed a b s false false false w

theorem pulses (j : Nat) (l : j<60) : beat (seed a b s w) j=true := by
  by_cases e : j<6
  · exact Rejoin.high (ready a b s) (mid w) j e
  by_cases f : j<12
  · rw [beat,show 2*j+1=12+(2*(j-6)+1) by omega,run_add,(stage1 _ _ _ _).eq]
    exact Rejoin.high (reset a b s false) (rail w) (j-6) (by rw [phaseSize];omega)
  rw [beat,show 2*j+1=24+(2*(j-12)+1) by omega,run_add,
    ((stage1 a b s w).join (stage2 a b s false w)).eq]
  exact Rejoin.high (accepted a b s false false false) (tape (script w)) (j-12)
    (by rw [routeSize];omega)

theorem continuing (j : Nat) :
    beat (seed a b s w) (60+j)=beat (writer a b s false false false w) j := by
  rw [beat,show 2*(60+j)+1=120+(2*j+1) by omega,run_add,(arrived _ _ _ _).eq]
  rfl

theorem quiet (e : Rejoin.verdict (selected a b s) w=none) :
    ¬doubleLow (seed a b s w) ∧ ∀j,beat (seed a b s w) j=true := by
  have g := sent a b s w
  rw [e,Dated] at g
  refine ⟨(arrived _ _ _ _).quiet g.2.2,?_⟩
  intro j
  by_cases l : j<60
  · exact pulses _ _ _ _ j l
  rw [show j=60+(j-60) by omega,continuing]
  exact g.2.1 _

theorem loud {i : Nat} (e : Rejoin.verdict (selected a b s) w=some i) :
    firstGap (seed a b s w) (120+date i) ∧ Missing (seed a b s w) (60+(10*i+10)) ∧
      flag (run (seed a b s w) (120+date i))=[true,true] := by
  have g := sent a b s w
  rw [e,Dated] at g
  refine ⟨(arrived _ _ _ _).loud g.2.2,⟨(continuing _ _ _ _ _).trans g.2.1.1,?_⟩,?_⟩
  · intro j l
    by_cases t : j<60
    · exact pulses _ _ _ _ j t
    rw [show j=60+(j-60) by omega,continuing]
    exact g.2.1.2 _ (by omega)
  rw [run_add,(arrived _ _ _ _).eq]
  exact g.1.2

theorem exact :
    Halts CTS.next marked (Rejoin.source (selected a b s) w) ↔ doubleLow ((code a b s).row w) := by
  rw [installed,Rejoin.mark]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,(loud _ _ _ _ e).1.1⟩
  intro g
  cases e : Rejoin.verdict (selected a b s) w with
  | none => exact False.elim ((quiet _ _ _ _ e).1 g)
  | some i => exact ⟨i,rfl⟩

theorem diagnostic :
    Halts CTS.next marked (Rejoin.source (answer a b s u v p) w) ↔
      doubleLow (repeatRow a b s u v p w) := by
  rw [Rejoin.mark]
  have g := resumed a b s u v p w
  constructor
  · rintro ⟨i,e⟩
    rw [e,Dated] at g
    exact ⟨_,((stage3 _ _ _ _ _ _ _).loud g.2.2).1⟩
  intro z
  cases e : Rejoin.verdict (answer a b s u v p) w with
  | none =>
    rw [e,Dated] at g
    exact False.elim ((stage3 _ _ _ _ _ _ _).quiet g.2.2 z)
  | some i => exact ⟨i,rfl⟩

end Rule30.ForwardLoom.Braid.Echo
