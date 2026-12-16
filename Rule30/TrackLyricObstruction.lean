import Rule30.TrackLyricGrid
import Rule30.TrackLyricSpacing

/-! A periodic controller can implement the mask. A periodic source
of the actual incoming pairs cannot implement the specified traffic
on a reporting instance, even with unbounded delays and omissions. -/
namespace Rule30.TrackLyric.Sender
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Penta.Toll.East
open TrackDuet (Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

variable {aux : Word → Word} {P : CTS.Program} {u : Word}
  {keep : Nat → Bool} {delay : Nat → Nat}
  (q : Ongoing P u)
  (w : Traffic P ((install aux).row u) u.length (aux u).length keep delay)

include q in
theorem exponential (aux : Word → Word) (delay : Nat → Nat) (k : Nat) :
    2^(3*k)≤delivered P ((install aux).row u) u.length (aux u).length delay k := by
  have a : 2^(3*k)≤TrackChorus.A P u k := by
    rw [TrackChorus.A,Queue.formula]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b := limits (TrackChorus.A P u k)
  rw [delivered,offer,age (mounted aux u) q]
  omega

include q w in
theorem missing (s p : Nat) (hp : 0<p) :
    ∃i,i≤(s+p).log2+1 ∧ ¬StrikeGrid.valid ((install aux).row u) (s+p*i) := by
  obtain ⟨i,hi,e⟩ := gap (exponential q aux delay) s p hp
  refine ⟨i,hi,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨k,_,f⟩ := w.1 _ a b
  exact e ⟨k,f.symm⟩

include q w in
theorem silence {cut p : Nat} (hp : 0<p)
    (cycle : ∀i,cut≤i → pickup ((install aux).row u) i →
      pickup ((install aux).row u) (i+p)) :
    ¬after ((install aux).row u) (524288*cut+70515) := by
  rintro ⟨t,lo,h⟩
  obtain ⟨s,eq,a,b⟩ := (words aux u t).mp h
  have train (j : Nat) : pickup ((install aux).row u) (s+p*j) := by
    induction j with
    | zero => rw [Nat.mul_zero,Nat.add_zero];exact b
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact cycle _ (by omega) ih
  obtain ⟨i,_,z⟩ := missing q w s (14*p) (by omega)
  apply z
  refine ⟨?_,?_⟩
  · rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact a
  rw [Nat.mul_comm 14 p,Nat.mul_assoc]
  exact train _

end Rule30.TrackLyric.Sender
