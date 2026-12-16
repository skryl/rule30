import Rule30.TrackVoltageShort

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

open Track.Timing (sticky first_low_mod second_high balanced)

theorem tenCells (c : Weave.Table) (s : Weave.State) (j : Nat)
    (ph : (iterateSource CTS.next (Weave.start c s) j).phase.val%4=2)
    (l : (iterateSource CTS.next (Weave.start c s) j).tape.length=10)
    (a : (iterateSource CTS.next (Weave.start c s) j).tape.head?=some true) :
    (iterateSource CTS.next (Weave.start c s) j).tape=ten := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    have d : 0<s.2.length := by
      apply Classical.byContradiction
      intro z
      have v : (Weave.start c s).tape=[] := by
        change Weave.input s.2=[]
        rw [Weave.empty,←List.length_eq_zero_iff]
        omega
      rw [sticky v j] at a
      contradiction
    by_cases b : j<8*s.2.length
    · exact False.elim (first_low_mod c s j b ph a)
    by_cases q : j<Weave.cost c s
    · rw [show j=8*s.2.length+(j-8*s.2.length) by omega,Code.plus,
        Weave.middleAt] at l a ⊢
      obtain ⟨x,v,w,e⟩ := second_high c s.1 (Weave.stream c s) (j-8*s.2.length)
        (by unfold Weave.cost at q;omega) a
      rw [e] at l ⊢
      exact short x v w l
    have g : 0<Weave.cost c s := by unfold Weave.cost;omega
    rw [show j=Weave.cost c s+(j-Weave.cost c s) by omega,
      Code.plus,Weave.step] at ph l a ⊢
    exact ih _ (by omega) _ ph l a

theorem unique (P w : Word) (j : Nat) :
    (atRank P w j).tape.length=10 ∧ (atRank P w j).tape.head?=some true ↔
      (atRank P w j).tape=ten := by
  constructor
  · rintro ⟨l,a⟩
    have t := balanced P w j
    rw [l] at t
    exact tenCells (machine P).compile (false,w) j (by
      change (atRank P w j).phase.val%4=2
      omega) l a
  intro h
  rw [h]
  exact ⟨rfl,rfl⟩

end Rule30.TrackSignal.Beacon
