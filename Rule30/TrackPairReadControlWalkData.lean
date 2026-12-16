import Rule30.TrackPairReadControlPattern

/-! The right edge, the returning eastern prefix, and a five-bit
motion test suffice on both dynamics. -/
namespace Rule30.TrackPairRead.Control.Walk
open Rotor.Front.Pair.Compass
open Queue (panel stop body)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem empty (p : CTS.Program) (w : Word) (i : Int) (h : site p (body w)<i) :
    (code p).row w i=false := by
  rw [moved,Queue.Flare.Mill.slide,Queue.encoded]
  exact Queue.outside p w _ (.inr (by unfold site at h;omega))

theorem ca (p : CTS.Program) (w : Word) :
    Sound p w (run ((code p).row w)) := by
  refine ⟨fun _ => .inl rfl,beyond p w,?_,?_⟩
  · intro t
    have g := Pulse.dark (empty p w) t
    refine ⟨g.1.trans ((selected p w _).mpr rfl),?_⟩
    intro i e
    have a := g.2 (i-t) (by unfold edge at e;omega)
    rw [Ruler.frame,Int.sub_add_cancel] at a
    exact a
  intro e a f h
  have d := Nat.le_trans (bounded f) (small e)
  have b : rank (2^e*3)=e := value e 1
  have k := recurrence p w (2^e*3) (a:=a) (by rw [b];exact d)
  rw [show stride p*(2^e*3)=mid p e by rw [mid,unit,←Nat.mul_assoc,Nat.mul_comm 3]] at k
  exact (selected p w a).mp (k.symm.trans h)

theorem conveyor (p : CTS.Program) (w : Word) :
    Sound p w (drift ((code p).row w)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    right
    funext i
    simpa [drift] using shiftStep ((code p).row w) t i
  · intro t
    rw [drift,Int.add_sub_cancel]
    exact empty p w _ (by unfold site;omega)
  · intro t
    constructor
    · rw [drift,edge,Int.add_sub_cancel]
      exact (selected p w _).mpr rfl
    intro i l
    exact empty p w _ (by unfold edge at l;omega)
  intro e a _ h
  rw [drift,Int.add_sub_cancel] at h
  exact (selected p w a).mp h

theorem identical (p : CTS.Program) (w : Word) (t : Nat) :
    alarm p (run ((code p).row w)) t ↔ alarm p (drift ((code p).row w)) t :=
  (correct p w (ca p w) t).trans (correct p w (conveyor p w) t).symm

theorem schedule (p : CTS.Program) (w : Word) (u : Nat) :
    alarm p (run ((code p).row w)) (mid p u) ↔ seen p w (stride p*u)=true := by
  have s := Four.enough p
  rw [correct p w (ca p w),center,event,Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by omega : 0<stride p)]
  simp [target]

theorem tail (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ alarm p (run ((code p).row w)) t) ↔
    Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,g⟩
    have v := ((correct p w (ca p w) t).mp g).1
    exact sound p w _ ((schedule p w _).mp (v ▸ g : alarm p (run ((code p).row w)) (mid p (cycle p t))))
  intro h
  obtain ⟨t,f,b⟩ := (late p w (cut*stride p)).mpr h
  have y := ((event p w t).mp b).1
  have d := Nat.div_add_mod t (stride p)
  rw [y,Nat.add_zero] at d
  have u : cut<t/stride p := by
    rw [Nat.mul_comm] at f
    apply Nat.lt_of_mul_lt_mul_left
    rw [d]
    exact f
  have s := Four.enough p
  have z := Nat.le_mul_of_pos_left (2^(t/stride p)) (by omega : 0<stride p)
  have k : t/stride p<2^(t/stride p) := Nat.lt_two_pow_self
  refine ⟨mid p (t/stride p),by unfold mid unit;omega,(schedule ..).mpr ?_⟩
  rw [d]
  exact b

end Rule30.TrackPairRead.Control.Walk
