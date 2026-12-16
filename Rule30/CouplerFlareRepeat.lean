import Rule30.CouplerFlareSecond
import Rule30.CouplerFlareRecovery

/-! The same word occurs before and after the next generated
copy. Erasing the real first catch leaves a later detection.
Changing the leading cell of the second copy delays it. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


theorem singleton (j t : Nat) : ((1:Nat) <<< j).testBit t=true ↔ t=j := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  omega

theorem restored (m : Nat → Nat) (t : Nat) (z : ∀ j,2878<j → m j=0) :
    history (late m) (2878+t)=run (history (late m) 2878) t :=
  uninterrupted _ _ _ (by intro i h _;rw [late,if_neg (by omega),z i h])

theorem earlyHistory (t : Nat) : history early t=branch 0 1 t := by
  rw [branch]
  split
  · rename_i h
    exact (common early blank t (by intro i u;rw [early,if_neg (by omega),blank])).trans (live t)
  rename_i h
  have g := uninterrupted early 170 (t-170)
    (by intro i u _;rw [early,if_neg (by omega)])
  rw [Nat.add_sub_of_le (by omega),altered] at g
  rw [one]
  exact g

theorem found (m : Nat → Nat) (t : Nat) (l : t≤16712) :
    packet (history m) t ↔ (hits m).testBit t=true :=
  symbol m t l

theorem intact (t : Nat) (l : t≤16712) :
    packet (run (board 0 true)) t ↔ t=2641 ∨ t=16536 := by
  rw [←show history blank=run (board 0 true) from funext live,found _ t l,ordinaryHits]
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem retry (t : Nat) (l : t≤16712) :
    packet (history erase) t ↔ t=16105 := by
  rw [found _ t l,droppedHits,singleton]

theorem firstChanged (t : Nat) (l : t≤16712) :
    ¬packet (history early) t := by rw [found _ t l,firstVeto,Nat.zero_testBit];decide

theorem nextChanged (t : Nat) (l : t≤16712) :
    packet (history (late blank)) t ↔ t=2641 := by
  rw [found _ t l,secondVeto,singleton]

theorem delayed (t : Nat) (l : t≤16712) :
    packet (history (late erase)) t ↔ t=16581 := by
  rw [found _ t l,recoveryVeto,singleton]

theorem exact (b : Bool) :
    (∃ t,packet (run ((code 0).row [b])) t) ↔ marked b := by
  rw [placed,mark]
  cases b
  · exact iff_of_false (fun ⟨t,u⟩ => noPacket t u) (by decide)
  exact iff_of_true ⟨2641,(intact _ (by decide)).mpr (.inl rfl)⟩ rfl

theorem repeated :
    packet (run (board 0 true)) 2641 ∧
    packet (run (board 0 true)) 16536 ∧
    ¬packet (history erase) 2641 ∧
    packet (history erase) 16105 ∧
    ¬packet (history (late erase)) 16105 :=
  ⟨(intact _ (by decide)).mpr (.inl rfl),(intact _ (by decide)).mpr (.inr rfl),
   fun h => absurd ((retry _ (by decide)).mp h) (by decide),
   (retry _ (by decide)).mpr rfl,fun h => absurd ((delayed _ (by decide)).mp h) (by decide)⟩

end Rule30.Coupler.FlareMark.Repeat
