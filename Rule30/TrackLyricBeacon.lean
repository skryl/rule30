import Rule30.TrackLyricCamera

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

open HiddenTile.Holly HiddenTile.Holly.Home.Nine
open Meter (tick)
def signal (m : Strike.Slot) := (data (Strike.packet m)).testBit 7

theorem value {x : Row} {Y : Lane} {t : Nat} {m : Strike.Slot}
    (g : Strike.Base (movie x Y t) m) : camera x Y t 6=signal m := by
  have w : ∀s : Strike.Slot,7<width (Strike.packet s) := by decide
  exact (g.word 7 (w m)).symm

theorem alternates (m : Strike.Slot) (b : Bool) :
    let a := tick false m
    let c := tick false a
    signal m=b → signal a=b → signal c=b → signal (tick false c)≠b := by
  decide +revert +kernel

variable {D : Lane} {T : Nat} {x : Row} (g : Strike.Base x 0)
  (u : Proper D) (p : 8*blockTime≤T) (z : blockTime∣T)

include g u p z in
theorem same (d : Nat) (l : blockTime∣d) :
    camera x D (T+d) (6-↑(2*T:Nat))=Strike.stock (6-↑(2*T:Nat)+1) := by
  obtain ⟨_,y⟩ := ready g u (Nat.dvd_add z l)
  exact y.base _ (by unfold blockTime at p;omega)

include g u p z in
theorem beacon (w : Band D T) :
    mismatch (camera x D) T (offset (camera x D) T)=true := by
  obtain ⟨m,v⟩ := ready g u (Nat.dvd_trans z (Nat.dvd_mul_left _ 3))
  let f := movie x D
  have a : Strike.Base (f (3*T+blockTime)) (tick false m) := by
    unfold f;rw [quiet w _ (by omega) (by omega)];exact v.pass
  have b : Strike.Base (f (3*T+2*blockTime)) (tick false (tick false m)) := by
    unfold f;rw [show 3*T+2*blockTime=3*T+blockTime+blockTime by omega,
      quiet w _ (by omega) (by omega)];exact a.pass
  have c : Strike.Base (f (3*T+3*blockTime)) (tick false (tick false (tick false m))) := by
    unfold f;rw [show 3*T+3*blockTime=3*T+2*blockTime+blockTime by omega,
      quiet w _ (by omega) (by omega)];exact b.pass
  unfold offset mismatch
  rw [same g u p z _ (Nat.dvd_zero _),same g u p z _ (Nat.dvd_refl _),
    same g u p z _ (Nat.dvd_mul_left _ 2)]
  rw [Nat.add_zero,value v]
  unfold f at a b c
  rw [value a,value b]
  split <;> rename_i h0
  · rw [same g u p z _ (Nat.dvd_zero _),Nat.add_zero,value v];exact h0
  split <;> rename_i h1
  · rw [same g u p z _ (Nat.dvd_refl _),value a];exact h1
  split <;> rename_i h2
  · rw [same g u p z _ (Nat.dvd_mul_left _ 2),value b];exact h2
  rw [same g u p z _ (Nat.dvd_mul_left _ 3),value c]
  simp at h0 h1 h2 ⊢
  exact alternates _ _ h0 h1 h2

end Rule30.TrackLyric
