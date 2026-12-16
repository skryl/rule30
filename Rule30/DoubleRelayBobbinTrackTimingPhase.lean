import Rule30.DoubleRelayBobbinTrackTimingSignature
import Rule30.DoubleRelayBobbinTrackTimingThirty
import Rule30.DoubleRelayBobbinTrackClosing

/-! At every raw command the same low 24 body bits detect the ten-bit
tape, independently of phase. The total length fixes the phase modulo
four. Only a warning or the final pulse can produce the signature. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Binary (body appended)
open TrackSignal (Legal atRank)
set_option Elab.async false

private theorem suffix {u v : Word} (h : Legal (u++v)) : Legal v := by
  obtain ⟨d,h⟩ := h
  induction u generalizing d with
  | nil => exact ⟨d,h⟩
  | cons x u ih =>
    cases x
    · exact ih _ h
    exact ih _ h.2

theorem low24 {w : Word} (g : Legal w) : body w%2^24=1024 ↔ w=ten := by
  constructor
  · intro h
    rcases pattern (w:=w) (by omega) with e|⟨v,rfl⟩
    · exact e
    rw [List.append_assoc] at g h ⊢
    have z := TrackSignal.residue (suffix g)
    rw [appended,ten_body,show ten.length=10 by rfl] at h
    have q := z.mp (by omega)
    rw [q,List.append_nil]
  intro h
  rw [h,ten_body]

private theorem rule_mod (P : Word) (i : Fin (Shape.table P).size) :
    ((Shape.table P).rules i).length%4=0 := by
  have v : (Shape.table P).rules i ∈ Shape.appendants P :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  have h := List.mem_map_of_mem (f:=List.length) v
  rw [Shape.lengths] at h
  simp at h
  rcases h with e|e|e|e|e <;> rw [e] <;> first | rfl | omega

theorem balanced (P w : Word) (j : Nat) :
    ((atRank P w j).phase.val+(atRank P w j).tape.length)%4=0 := by
  have step (c : CTS.Config (Shape.table P)) :
      (c.phase.val+c.tape.length)%4=0 →
      ((CTS.next c).phase.val+(CTS.next c).tape.length)%4=0 := by
    obtain ⟨i,u⟩ := c
    intro h
    cases u with
    | nil => exact h
    | cons b u =>
      have v := rule_mod P i
      change (i.val+(b::u).length)%4=0 at h
      rw [List.length_cons] at h
      change ((i.val+1)%8+(if b then u++(Shape.table P).rules i else u).length)%4=0
      split <;> (try rw [List.length_append]) <;> omega
  have run (c : CTS.Config (Shape.table P)) (h : (c.phase.val+c.tape.length)%4=0) :
      let v := iterateSource CTS.next c j
      (v.phase.val+v.tape.length)%4=0 := by
    induction j generalizing c with
    | zero => exact h
    | succ j ih => exact ih _ (step _ h)
  apply run (boundary P w)
  change (0+(Weave.input w).length)%4=0
  rw [Weave.length]
  omega

theorem pair (P w : Word) (j : Nat) :
    (atRank P w j).tape=ten ↔ atRank P w j=pulse P ∨ atRank P w j=warning P := by
  have a := balanced P w j
  generalize d : atRank P w j=x at *
  obtain ⟨q,u⟩ := x
  change u=ten ↔ _
  change (q.val+u.length)%4=0 at a
  constructor
  · rintro rfl
    have v : q.val<8 := q.isLt
    rw [show ten.length=10 by rfl] at a
    have d : q.val=6 ∨ q.val=2 := by omega
    rcases d with t|t
    · exact Or.inl (congrArg (fun f => CTS.Config.mk f ten) (Fin.ext t))
    exact Or.inr (congrArg (fun f => CTS.Config.mk f ten) (Fin.ext t))
  rintro (e|e) <;> exact congrArg CTS.Config.tape e

theorem phaseFree (P w : Word) (hP : 0<P.length) (j : Nat) :
    body (atRank P w j).tape%2^24=1024 ↔ atRank P w j=pulse P ∨ atRank P w j=warning P :=
  (low24 (TrackSignal.legal (List.length_pos_iff.mp hP) w j)).trans (pair P w j)

theorem phaseMod (P w : Word) (j : Nat) :
    (atRank P w j).phase.val%4=2 ∧ body (atRank P w j).tape%2^20=1024 ↔
      atRank P w j=pulse P ∨ atRank P w j=warning P := by
  rw [←pair]
  constructor
  · rintro ⟨ph,a⟩
    exact recover_mod (machine P).compile (false,w) j ph a
  intro e
  have b := balanced P w j
  rw [e,show ten.length=10 by rfl] at b
  rw [e,ten_body]
  exact ⟨by omega,rfl⟩

theorem either_deadline (P w : Word) (hP : 0<P.length) (j : Nat)
    (g : body (atRank P w j).tape%2^24=1024) :
    Ends (boundary P w) (j+10) ∨ Ends (boundary P w) (j+30) := by
  rcases (phaseFree P w hP j).mp g with e|e
  · exact Or.inl ((pulse_ends hP).earlier (j:=j) e (by decide))
  have r : Ends (warning P) 30 := warn30 P hP
  exact Or.inr (r.earlier (j:=j) e (by decide))

theorem detected {P w : Word} (a : Approaches P w) (hP : 0<P.length) :
    (∃j,body (atRank P w j).tape%2^24=1024) ↔
      Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,g⟩
    rcases either_deadline _ _ hP j g with e|e <;> exact e.terminal
  intro e
  obtain ⟨j,r⟩ := (a e).last10 hP
  exact ⟨j,(phaseFree P w hP j).mpr (.inl r)⟩

end Rule30.DoubleRelay.Bobbin.Track.Timing
