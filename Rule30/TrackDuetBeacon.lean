import Rule30.TrackDuetPeriod

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open HiddenTile hiding Ready
open HiddenTile.Holly HiddenTile.Holly.Home.Nine

def signal (m : Slot) := (data (phase m)).testBit 6

theorem value {x : Row} {m : Slot} (g : Ready x m) : x 6=signal m := by
  have w : ∀s : Slot,6<width (phase s) := by decide
  exact (g.word 6 (w m)).symm

theorem alternates (m : Slot) (b : Bool) :
    let a := tick false m
    let c := tick false a
    signal m=b → signal a=b → signal c=b → signal (tick false c)≠b := by
  decide +revert +kernel

def mismatch (f : Film) (T d : Nat) :=
  f (3*T+d) 6 != f (T+d) (6-↑(2*T:Nat))

def offset (f : Film) (T : Nat) :=
  if mismatch f T 0 then 0 else if mismatch f T blockTime then blockTime
  else if mismatch f T (2*blockTime) then 2*blockTime else 3*blockTime

theorem bound (f : Film) (T : Nat) : offset f T≤3*blockTime := by
  unfold offset;repeat' split <;> try omega

variable {D : Dates} {T : Nat} {x : Row} (g : Ready x (slot 0))
  (h : Schedule D) (p : 8*blockTime≤T) (z : blockTime∣T)

include g h p z in
theorem same (d : Nat) (l : blockTime∣d) :
    before x D (T+d) (6-↑(2*T:Nat))=ForwardLoom.B75.Meter.stock (6-↑(2*T:Nat)) := by
  obtain ⟨_,y⟩ := ready h g (Nat.dvd_add z l)
  exact y.base _ (by unfold blockTime at p;omega)

include g h p z in
theorem beacon (w : Band D T) :
    mismatch (before x D) T (offset (before x D) T)=true := by
  obtain ⟨m,v⟩ := ready h g (Nat.dvd_trans z (Nat.dvd_mul_left _ 3))
  let f := before x D
  have a : Ready (f (3*T+blockTime)) (tick false m) := by
    unfold f;rw [quiet w _ (by omega) (by omega)];exact v.next
  have b : Ready (f (3*T+2*blockTime)) (tick false (tick false m)) := by
    unfold f;rw [show 3*T+2*blockTime=3*T+blockTime+blockTime by omega,
      quiet w _ (by omega) (by omega)];exact a.next
  have c : Ready (f (3*T+3*blockTime)) (tick false (tick false (tick false m))) := by
    unfold f;rw [show 3*T+3*blockTime=3*T+2*blockTime+blockTime by omega,
      quiet w _ (by omega) (by omega)];exact b.next
  unfold offset mismatch
  rw [same g h p z _ (Nat.dvd_zero _),same g h p z _ (Nat.dvd_refl _),
    same g h p z _ (Nat.dvd_mul_left _ 2)]
  rw [Nat.add_zero,value v]
  unfold f at a b c
  rw [value a,value b]
  split <;> rename_i h0
  · rw [same g h p z _ (Nat.dvd_zero _),Nat.add_zero,value v];exact h0
  split <;> rename_i h1
  · rw [same g h p z _ (Nat.dvd_refl _),value a];exact h1
  split <;> rename_i h2
  · rw [same g h p z _ (Nat.dvd_mul_left _ 2),value b];exact h2
  rw [same g h p z _ (Nat.dvd_mul_left _ 3),value c]
  simp at h0 h1 h2 ⊢
  exact alternates _ _ h0 h1 h2

end Rule30.TrackDuet
