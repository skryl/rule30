import Rule30.CompassBellApertureSevenSoundPortStrideRead

/-! A uniform Simulation. The reader's site, duration and next location
are independent of the fixed detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Watched.Control.Seven.Edge

def Running (c : CTS.Config program) (x : Row) (b : Int) :=
  ∃p k a, c=config p k a ∧ Frame x b p k a

def Dark (x : Row) (t : Nat) := ∀i<t, ¬Sound.alarmBit.fires (run x i)

variable {x : Row} {b : Int} {p a : Bool} {k u t : Nat} {c : CTS.Config program}

theorem quietFace (h : Lower x 0 t) (e : ∀i<u,¬hit (run x i) 0) :
    Lower (run x u) 0 (t+u) ∧ Dark x (u+1) := by
  have a (j : Nat) (q : j≤u) : Lower (run x j) 0 (t+j) := by
    induction j with
    | zero => exact h
    | succ j ih => exact (ih (by omega)).next (e _ (by omega))
  exact ⟨a u (by omega),fun i l=>Sound.silent (a i (by omega))⟩

theorem Frame.root (h : Frame x b p k a) : Lower x 0 (phase p) := by
  obtain ⟨⟨n,g⟩,e⟩ := h
  have f := e.wall
  cases a with
  | false =>
    rw [show b+lane (rail k false)=0+lane (n+k) by simp [lane,rail] at *;omega] at f
    exact behind f
  | true =>
    rw [show b+lane (rail k true)=0+lane n by simp [lane,rail] at *;omega] at f
    exact behind f

theorem Frame.dark (h : Frame x b p k a) (l : a=true ∨ u≤gap p+1677*k) :
    Dark x u := by
  suffices e : ∀i<u,¬hit (run x i) 0 from fun i q=>
    (quietFace h.root e).2 i (by omega)
  cases a with
  | false =>
    obtain ⟨n,_,⟨_,f⟩,_⟩ := h.quiet
    simp only [Bool.false_eq_true,false_or] at l
    exact fun i q=>f i (by omega)
  | true => exact fun i _=>h.quiet i

theorem Running.correct (h : Running c x b) : Correct x b c := by
  obtain ⟨_,_,_,rfl,u⟩ := h
  exact u.correct

theorem Running.advance (h : Running c x b) (q : ¬CTS.halted c) :
    0<ticks x b ∧ Running (CTS.next c) (run x (ticks x b)) (move x b) ∧ Dark x (ticks x b) := by
  obtain ⟨p,k,a,rfl,u⟩ := h
  cases p with
  | false =>
    cases k with
    | zero =>
      cases a
      · exact False.elim (q rfl)
      rw [ticks,move,u.center.o,u.center.r]
      exact ⟨by decide,⟨true,0,true,recycle,u.hold⟩,u.dark (.inl rfl)⟩
    | succ k =>
      rw [ticks,move,u.lead.o,u.lead.r]
      exact ⟨by decide,⟨true,k,a,pop k a,u.slide⟩,u.dark (.inr (by simp [gap];omega))⟩
  | true =>
    cases k with
    | zero =>
      cases a
      · rw [ticks,move,u.center.o,u.center.r]
        exact ⟨by decide,⟨false,0,false,append _ _,u.wait⟩,u.dark (.inr (by decide))⟩
      rw [ticks,move,u.center.o,u.center.r]
      exact ⟨by decide,⟨false,0,true,append _ _,u.write⟩,u.dark (.inl rfl)⟩
    | succ k =>
      rw [ticks,move,u.lead.o,u.lead.r]
      exact ⟨by decide,⟨false,k+1,a,append _ _,u.wait⟩,u.dark (.inr (by simp [gap];omega))⟩

theorem Running.finish (h : Running c x b) (q : CTS.halted c) :
    ∃n : Nat,b=lane n ∧ Pulse (run x (3+1677*n)) 0 ∧
      Dark x (4+1677*n) ∧ Sound.alarmBit.fires (run x (4+1677*n)) := by
  have z := h.correct.halted.mpr q
  obtain ⟨p,k,a,rfl,u⟩ := h
  cases k with
  | succ k =>
    rw [u.lead.e] at z
    contradiction
  | zero =>
    rw [u.center.e] at z
    simp only [Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at z
    obtain ⟨rfl,rfl⟩ := z
    obtain ⟨n,g,f,s⟩ := u.quiet
    rw [Nat.add_zero] at f s
    rw [show b+lane 0=b by simp [lane]] at g
    have e := quietFace u.root f.2
    refine ⟨n,g,s,?_⟩
    rw [show 4+1677*n=3+1677*n+1 by omega]
    exact ⟨e.2,(Sound.alarmBit_iff _).mpr
      (Sound.disturbed e.1 ((atZero _).mpr f.1) (by simp [phase,gap];omega))⟩

def sim : Simulation (@CTS.next program) CTS.halted Sound.alarmBit where
  Rel c x := ∃b, Running c x b
  finish := by
    rintro c x ⟨b,h⟩ q
    obtain ⟨n,_,_,_,f⟩ := h.finish q
    exact ⟨_,f⟩
  advance := by
    rintro c x ⟨b,h⟩ q
    obtain ⟨l,e,g⟩ := h.advance q
    exact ⟨_,l,⟨_,e⟩,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
