import Rule30.TrackLyricHorizon

/-! The entire leading frame, including its bank, is identical for every
CM2 table and state. A sensor satisfying just soundness must stay silent
through this common cone. This lower bound uses no traffic hypothesis. -/
namespace Rule30.TrackLyric.Sender
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East
open DoubleRelay.Bobbin
open Track.Latch hiding input
open scoped List
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1500

def banner :=
  Weave.input (headBlock Fixed.alphabet false (bank Fixed.alphabet Fixed.controller))

theorem compiled (p : Two.CM.Table) (s : Two.CM.State) :
    banner <+: input p s := by
  apply mapPrefix
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem magnitude : (enlarge Fixed.alphabet).B=2097152 := by
  rw [Track.Alphabet.B,Track.Alphabet.h]
  have b : (enlarge Fixed.alphabet).n=Fixed.alphabet.n+1 := rfl
  rw [b,Fixed.alphabet,(Weave.Counter.Small.full _).1,Universal.size_eq]
  have t : (3*(312*719+1)+2).log2=19 := by
    have b : 19≤(3*(312*719+1)+2).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
    have u : (3*(312*719+1)+2).log2<20 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [t]

theorem horizon : 36028798629576716≤12+2*banner.length := by
  have c := (enlarge Fixed.alphabet).capacity_min Fixed.controller
  rw [magnitude] at c
  rw [banner,Weave.length,head_length_bank,bank_length,Track.Alphabet.size,magnitude]
  omega

theorem unchanged (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (t : Nat) (l : t<36028798629576716) :
    StrikeGrid.single ((install aux).row (input p s)) t ↔
      StrikeGrid.single ((install (fun _ => [])).row banner) t := by
  have criterion (a : Word → Word) (v : Word) :
      StrikeGrid.single ((install a).row v) t ↔
      ∃k,t=524288*k+70515 ∧ k%14=5 ∧ pickup ((install a).row v) k :=
    words _ _ _
  rw [criterion,criterion]
  apply exists_congr
  intro k
  by_cases e : t=524288*k+70515
  · have h := horizon
    rw [blind (compiled p s) (fun _ => []) aux k (by omega)]
  simp [e]

theorem mustWait {aux : Word → Word}
    (sound : ∀p s,after ((install aux).row (input p s)) 0 → Two.CM.Terminates p s)
    (p : Two.CM.Table) (s : Two.CM.State) (t : Nat)
    (z : StrikeGrid.single ((install aux).row (input p s)) t) :
    36028798629576716≤t := by
  apply Nat.le_of_not_lt
  intro h
  have y := (unchanged p s aux t h).mp z
  have g := (unchanged Two.CM.example3 ⟨0,0,0⟩ aux t h).mpr y
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result 0 0).mp
    (sound _ _ ⟨t,Nat.zero_le _,g⟩))

end Rule30.TrackLyric.Sender
