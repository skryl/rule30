import Rule30.DoubleRelayBobbinTrackTimingGeneration
import Rule30.DoubleRelayBobbinTrackTimingLast

/-! A twenty-bit observation at phase six determines the entire last
ten-bit tape. This applies at every literal command, and the record
argument even works for an arbitrary Weave table. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Binary (body)
open TrackSignal (atRank table)
set_option Elab.async false

theorem recover_mod (c : Weave.Table) (s : Weave.State) (j : Nat)
    (ph : (iterateSource CTS.next (Weave.start c s) j).phase.val%4=2)
    (a : body (iterateSource CTS.next (Weave.start c s) j).tape%2^20=1024) :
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
      rw [sticky v j,body] at a
      contradiction
    by_cases b : j<8*s.2.length
    · exact False.elim (first_low_mod c s j b ph (high_of_body a))
    by_cases q : j<Weave.cost c s
    · rw [show j=8*s.2.length+(j-8*s.2.length) by omega,Code.plus,
        Weave.middleAt] at a ⊢
      obtain ⟨x,v,w,e⟩ := second_high c s.1 (Weave.stream c s) (j-8*s.2.length)
        (by unfold Weave.cost at q; omega) (high_of_body a)
      rcases pattern a with f|f
      · exact f
      rw [e] at f
      exact (single x v w f).elim
    have g : 0<Weave.cost c s := by unfold Weave.cost;omega
    rw [show j=Weave.cost c s+(j-Weave.cost c s) by omega,
      Code.plus,Weave.step] at ph a ⊢
    exact ih _ (by omega) _ ph a

theorem recover (c : Weave.Table) (s : Weave.State) (j : Nat)
    (ph : (iterateSource CTS.next (Weave.start c s) j).phase.val=6)
    (a : body (iterateSource CTS.next (Weave.start c s) j).tape%2^20=1024) :
    (iterateSource CTS.next (Weave.start c s) j).tape=ten :=
  recover_mod c s j (by rw [ph]) a

theorem signature (P w : Word) (j : Nat) (ph : (atRank P w j).phase.val=6) :
    body (atRank P w j).tape%2^20=1024 ↔
    (atRank P w j).tape=true::List.replicate 9 false := by
  constructor
  · exact recover (machine P).compile (false,w) j ph
  intro e
  rw [e,show true::List.replicate 9 false = ten from rfl,ten_body]

theorem deadline (P w : Word) (j : Nat) (ph : (atRank P w j).phase.val=6)
    (a : body (atRank P w j).tape%2^20=1024) (k : Nat) :
    CTS.halted (atRank P w (j+k)) ↔ 10≤k := by
  have v := (signature P w j ph).mp a
  have b : (atRank P w j).tape.length=10 := by rw [v];rfl
  have e : (Code.pass (atRank P w j)).tape=[] := by
    have q : (atRank P w j).phase=⟨6,by change 6<8;decide⟩ := Fin.ext ph
    rw [Code.pass,q,v]
    rfl
  rw [CTS.halted,atRank,Code.plus,←atRank]
  by_cases l : 10≤k
  · apply iff_of_true _ l
    rw [show k=(atRank P w j).tape.length+(k-10) by omega, Code.plus, Code.cycle]
    exact sticky e _
  exact iff_of_false (before_generation _ (by omega)) l

end Rule30.DoubleRelay.Bobbin.Track.Timing
