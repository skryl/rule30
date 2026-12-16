import Rule30.WatchHeadCanalTwinNorWriteResult

/-! A sufficient condition for chaining the physical three-command
blocks into one tag computation. Each block consumes its three
heads and puts its append at the back of the actual remaining tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Rule30.CyclicScan.Twin (Bits)
open Meter.Thirteen.Cycle (program)
open Flare.Focus.Path (state plus)
open Compass.Pulse (Word)
open Write (Program Instruction consumed appended eval Triple)
set_option Elab.async false

def Fits : Program → Bits → Word → Word → Prop
  | [],_,w,v => w=v
  | op::p,z,w,v => ∃u,w=consumed op.1 z++u ∧ Fits p (op.2 z) (u++appended op.1 z) v

variable {p q : Program} {op : Instruction} {z : Bits} {w v r : Word}

theorem Fits.thenDo (a : Fits p z w v) (b : Fits q (eval p z) v r) : Fits (p++q) z w r := by
  induction p generalizing z w with
  | nil =>
    rw [Fits] at a
    rw [List.nil_append,a]
    exact b
  | cons op p ih =>
    rw [Fits] at a
    obtain ⟨u,l,t⟩ := a
    rw [List.cons_append,Fits]
    exact ⟨u,l,ih t b⟩

theorem three (m : Write.Mode) (z : Bits) (u : Word) :
    state program (consumed m z++u) 3=CTS.initial program (u++appended m z) :=
  (Write.exactThree m z u).2

theorem skip (m : Write.Mode) (z : Bits) (u : Word) (i : Nat) :
    state program (consumed m z++u) (3+i)=state program (u++appended m z) i := by
  rw [state,plus]
  change iterateSource CTS.next (state program _ 3) i=_
  rw [three];rfl

theorem Fits.endState (h : Fits p z w v) :
    state program w (3*p.length)=CTS.initial program v := by
  induction p generalizing z w with
  | nil =>
    rw [Fits] at h
    rw [h];rfl
  | cons op p ih =>
    rw [Fits] at h
    obtain ⟨u,l,t⟩ := h
    rw [l,List.length_cons,show 3*(p.length+1)=3+3*p.length by omega,skip]
    exact ih t

theorem Fits.future (h : Fits p z w v) (i : Nat) :
    state program w (3*p.length+i)=state program v i := by
  rw [state,plus]
  change iterateSource CTS.next (state program _ _) _=_
  rw [h.endState];rfl

theorem Fits.before (h : Fits p z w v) {i : Nat} (l : i<3*p.length) :
    ¬CTS.halted (state program w i) := by
  induction p generalizing z w i with
  | nil => simp at l
  | cons op p ih =>
    rw [Fits] at h
    obtain ⟨u,rfl,t⟩ := h
    rw [List.length_cons] at l
    by_cases e : 3≤i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [skip]
      exact ih t (by omega)
    have b : i=0 ∨ i=1 ∨ i=2 := by omega
    unfold CTS.halted consumed
    split
    · rcases b with rfl|rfl|rfl <;> simp [state,iterateSource,CTS.initial,CTS.next]
    generalize (if op.1=Write.send then !z.2 else decide (op.1=Write.one))=a
    cases a <;> rcases b with rfl|rfl|rfl <;>
      simp [state,iterateSource,CTS.initial,CTS.next,Write.letter,program]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
