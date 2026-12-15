import Rule30.CompassBellApertureSevenSoundPortSpoolRead

/-! A simulation with a step chosen by local pins on the current row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane Dark)
open Watched.Control.Seven.Edge

def Running (c : CTS.Config program) (x : Row) (b : Int) :=
  ∃q i k a,b=lane i ∧ c=state q i k a ∧ Frame x q i k a

variable {x : Row} {b : Int} {i k : Nat} {q : Q} {a : Bool} {c : CTS.Config program}

theorem Running.correct (h : Running c x b) : Correct x b c := by
  obtain ⟨_,_,_,_,rfl,rfl,u⟩ := h
  exact u.correct

theorem Frame.loaded (h : Frame x q i k a) : Running (state q i k a) x (lane i) :=
  ⟨_,_,_,_,rfl,rfl,h⟩

theorem Frame.bar (h : Frame x .a i (k+1) a) : ¬CTS.halted (state .a i (k+1) a) := by
  intro d
  have f := h.correct.halted.mpr d
  rw [h.initial.e] at f
  contradiction

theorem Running.advance (h : Running c x b) (d : ¬CTS.halted c) :
    0<ticks x b ∧ Running (CTS.next c) (run x (ticks x b)) (move x b) ∧ Dark x (ticks x b) := by
  obtain ⟨q,i,k,a,rfl,rfl,u⟩ := h
  rw [ticks,move,u.mode]
  cases q with
  | a =>
    have s : CTS.next (state .a i k a)=state .b i k a := by
      cases k
      · cases a
        · exact False.elim (d rfl)
        exact liveA _
      exact push _ _ _
    rw [s]
    exact ⟨show 0<5 by decide,(u.nextB d).loaded,u.dark (t:=5) (.inr (by simp [gap,age];omega))⟩
  | b =>
    have s : CTS.next (state .b i k a)=state .c i k a := by
      cases k
      · cases a
        · cases u.valid rfl rfl
        have l := u.live rfl rfl
        cases i
        · omega
        exact liveB _
      exact shift _ _ _
    rw [s]
    exact ⟨show 0<6 by decide,u.nextC.loaded,u.dark (t:=6) (.inr (by simp [gap,age];omega))⟩
  | c =>
    have s : CTS.next (state .c i k a)=state .d i k a := by
      cases k
      · cases a
        · cases u.valid rfl rfl
        exact liveC _
      exact skip _ _ _
    rw [s]
    exact ⟨show 0<6 by decide,u.nextD.loaded,u.dark (t:=6) (.inr (by simp [gap,age];omega))⟩
  | d =>
    cases k
    · cases a
      · cases u.valid rfl rfl
      have l := u.live rfl rfl
      cases i
      · omega
      rw [liveD,u.last.h]
      exact ⟨by decide,u.returnA.loaded,u.dark (t:=9) (.inl rfl)⟩
    rw [consume,u.initial.h,←show lane (i+1)=lane i+533 by unfold lane;omega] <;>
      exact ⟨by decide,u.slide.loaded,u.dark (t:=1660) (.inr (by omega))⟩

theorem Running.finish (h : Running c x b) (d : CTS.halted c) :
    ∃i,b=lane i ∧ Pulse (run x (23+1677*i)) 0 ∧ Dark x (24+1677*i) ∧
      Sound.alarmBit.fires (run x (24+1677*i)) := by
  have l := h.correct.halted.mpr d
  obtain ⟨q,i,k,a,rfl,rfl,u⟩ := h
  cases k
  case succ =>
    rw [u.initial.e] at l
    contradiction
  cases a
  case true =>
    rw [u.last.e] at l
    contradiction
  have f := u.valid rfl rfl
  subst q
  obtain ⟨v,w⟩ := u.route
  rw [Nat.mul_zero,Nat.add_zero] at v w
  have e := Stride.quietFace u.root v.2
  refine ⟨i,rfl,w,?_⟩
  rw [show 24+1677*i=23+1677*i+1 by omega]
  exact ⟨e.2,(Sound.alarmBit_iff _).mpr
    (Sound.disturbed e.1 ((atZero _).mpr v.1) (by simp [tone,gap,age];omega))⟩

def sim : Simulation (@CTS.next program) CTS.halted Sound.alarmBit where
  Rel c x := ∃b,Running c x b
  finish := by
    rintro c x ⟨b,h⟩ d
    obtain ⟨i,_,_,_,e⟩ := h.finish d
    exact ⟨_,e⟩
  advance := by
    rintro c x ⟨b,h⟩ d
    obtain ⟨l,e,w⟩ := h.advance d
    exact ⟨_,l,⟨_,e⟩,w⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
