import Rule30.CompassQueueFlareReel

/-! The two finite passes and every continuing step. Any surviving one regenerates indefinitely. Without one the first empty state is exactly at command four times the number of pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {i p j : Nat}

def active (v : Word) (j : Nat) := j<4*v.length ∨ true ∈ v
def allowed (v : Word) (j : Nat) := j≤4*v.length ∨ true ∈ v

theorem stable (l : 2*v.length≤p) :
    second v p=(live (v.count true)).tail := by
  rw [second,if_neg (by simp [show ¬p<v.length by omega]),final l]

theorem steps (h : active v (2*p)) :
    Spool.Next (low (tape v p)) (high (second v p)) ∧
    Spool.Next (high (second v p)) (low (tape v (p+1))) := by
  by_cases a : p<v.length
  · exact intervening a
  by_cases b : p<2*v.length
  · have g := returning (v:=v) (i:=p-v.length) (by omega)
    dsimp only at g
    rw [Nat.add_sub_of_le (by omega : v.length≤p)] at g
    exact g
  have e := List.count_pos_iff.mpr (h.resolve_left (by omega))
  obtain ⟨r,f⟩ : ∃r,v.count true=r+1 := ⟨v.count true-1,by omega⟩
  rw [final (by omega),final (by omega),stable (by omega),f,
    live,List.tail_cons]
  refine ⟨first_zero _,?_⟩
  have z := second_step (live r)
  rw [end_pair] at z
  exact z

theorem beginning (v : Word) : tape v 0=input v := by
  rw [leading (Nat.zero_le _),lead]
  simp [written]

theorem successor (v : Word) (j : Nat) : source v (j+1)=CTS.next (source v j) :=
  Spool.advance _ _

theorem even (h : allowed v (2*p)) : source v (2*p)=low (tape v p) := by
  induction p with
  | zero => rw [beginning];rfl
  | succ p ih =>
    have g := steps (v:=v) (p:=p) (h.imp_left (by omega))
    rw [show 2*(p+1)=2*p+1+1 by omega,successor,successor,
      ih (h.imp_left (by omega)),g.1.2,g.2.2]

theorem odd (h : active v (2*p)) : source v (2*p+1)=high (second v p) := by
  rw [successor,even (h.imp_left (by omega)),(steps h).1.2]

theorem unpack (h : allowed v j) : source v j=view v j := by
  rw [view]
  split
  · exact (congrArg (source v) (show j=2*(j/2) by omega)).trans
      (even (h.imp_left (by omega)))
  exact (congrArg (source v) (show j=2*(j/2)+1 by omega)).trans
    (odd (h.imp_left (by omega)))

theorem nonempty (h : active v j) : ¬CTS.halted (source v j) := by
  have g : active v (2*(j/2)) := h.imp_left (by omega)
  rw [unpack (h.imp_left (by omega)),view]
  split
  · exact (steps g).1.1
  exact (steps g).2.1

theorem generated (v : Word) : source v (2*v.length)=low (written v) := by
  rw [even (Or.inl (by omega)),leading (Nat.le_refl _),(complete v).1]

theorem surviving (v : Word) : source v (4*v.length)=low (live (v.count true)) := by
  rw [show 4*v.length=2*(2*v.length) by omega,even (.inl (by omega)),final (Nat.le_refl _)]

theorem finished (h : true ∉ v) : source v (4*v.length)=low [] := by
  rw [surviving,List.count_eq_zero.mpr h]
  rfl

theorem halts (v : Word) :
    Halts CTS.next CTS.halted (CTS.initial program (input v)) ↔ true ∉ v := by
  constructor
  · rintro ⟨j,w⟩ h
    exact nonempty (v:=v) (j:=j) (.inr h) w
  intro h
  refine ⟨4*v.length,?_⟩
  change CTS.halted (source v _)
  rw [finished h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
