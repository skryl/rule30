import Rule30.CompassBellApertureSevenSoundPortStridePair
import Rule30.CompassBellApertureSevenSoundPortStrideOne

/-! On every lap both generated cells are individually operative.
These diagnostic alarms are local to the last read station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Packet Watched.Control.Seven.Edge

variable {x : Row} {b : Int} {t k : Nat}

private theorem atHere {w : List Bool} (q : stop x b=true) (h : wordHere x b=w) :
    Reads x b w :=
  ⟨0,fun i hi=>by omega,by simpa using q,by rw [expand,if_pos rfl,h]⟩

private theorem oddHere (h : Lower x b t) (u : t%13=6) : odd x b=true := by
  rw [odd,show b-2=b-↑(2:Nat) by omega,h.phase (u:=6) u];rfl

private theorem evenHere (h : Lower x b t) (u : t%13=8) : odd x b=false := by
  rw [odd,show b-2=b-↑(2:Nat) by omega,h.phase (u:=8) u];rfl

private theorem gone (o : odd x b=false) (v : vacant x b=true) :
    Correct x b (whole 0 false) := by
  refine ⟨o,by rw [empty,o,v];rfl,fun e=>False.elim (e rfl),?_,?_⟩
  · rw [writes,o];rfl
  exact atHere (by rw [stop,o,v];rfl) (by rw [wordHere,o,v];rfl)

private theorem zero (o : odd x b=true) (h : head x b=false) (w : x (b+5)=false) :
    Correct x b (half 0 false) ∧ ticks x b=2 ∧ move x b=b := by
  refine ⟨⟨o,by rw [empty,o];rfl,fun _=>by rw [h];rfl,?_,?_⟩,?_,?_⟩
  · rw [writes,o,h];rfl
  · exact atHere (by rw [stop,o,w];rfl) (by rw [wordHere,o,h];rfl)
  · rw [ticks,stay,o,w];rfl
  rw [move,o];rfl

private theorem two (o : odd x b=false) (h : head x b=true) (w : x (b+5)=false)
    (v : vacant x b=false) (r : localPair x b=true) :
    Correct x b (whole 1 false) ∧ ticks x b=11 ∧ move x b=b := by
  refine ⟨⟨o,by rw [empty,o,v];rfl,fun _=>by rw [h];rfl,?_,?_⟩,?_,?_⟩
  · rw [writes,o];rfl
  · exact atHere (by rw [stop,o,v,r];rfl) (by rw [wordHere,o,v,h,w];rfl)
  · rw [ticks,stay,o,r];rfl
  rw [move,stay,o,r];rfl

private theorem removed {z : Nat} (w : Has x (b+1) 4 z) (a : z=0 ∨ z=10) :
    vacant x b=true := by
  rcases a with rfl|rfl
  · rw [vacant,show b+4=b+1+↑(3:Nat) by omega,←w 3 (by decide)]
    rfl
  rw [vacant,show b+2=b+1+↑(1:Nat) by omega,←w 1 (by decide)]
  exact Bool.or_true _

theorem atRoot (p : 0<k) (h : trace x 0 t k) (q : First x 0 k) (l : (t+k)%13=11) :
    Dark x (k+1) ∧ Sound.alarmBit.fires (run x (k+1)) :=
  ⟨(quietFace (h.1 0 p).1 q.2).2,
    (Sound.alarmBit_iff _).mpr (Sound.disturbed h.2 ((atZero _).mpr q.1) l)⟩

theorem singleEdit (h : Frame x b true 0 true) :
    let y := Sentry.flip x (b+6)
    head x b=true ∧ Correct x b (half 0 true) ∧
    (Correct y b (half 0 false) ∧ ticks y b=2 ∧ move y b=b) ∧
    Correct (run y 2) b (whole 0 false) ∧
    trace y b 6 5 ∧ First y b 5 := by
  have e := h.endpt
  rw [show b+lane (rail 0 true)=b by simp [lane,rail]] at e
  obtain ⟨d,f,w⟩ := Audit.editOne e
  have o := h.center.o
  have u : head x b=true := h.center.h
  have v : x (b+5)=false := h.center.u
  refine ⟨u,h.correct,?_,gone (evenHere (d.1 2 (by decide)).1 (by decide)) (removed w (.inl rfl)),d,f⟩
  unfold head at u
  unfold odd at o
  apply zero <;> simp [odd,head,Sentry.flip,Tower.trial,o,u,v] <;> omega

theorem pairEdit (h : Frame x b false 0 true) :
    let y := Sentry.flip x (b+5)
    x (b+5)=true ∧ Correct x b (whole 0 true) ∧
    (Correct y b (whole 1 false) ∧ ticks y b=11 ∧ move y b=b) ∧
    (Correct (run y 11) b (half 0 false) ∧ ticks (run y 11) b=2 ∧ move (run y 11) b=b) ∧
    Correct (run y 13) b (whole 0 false) ∧
    trace y b 8 16 ∧ First y b 16 := by
  have e := h.endpt
  rw [show b+lane (rail 0 true)=b by simp [lane,rail]] at e
  obtain ⟨d,f,g,w⟩ := Audit.editPair e
  have o := h.center.o
  have u : head x b=true := h.center.h
  have v : x (b+5)=true := h.center.u
  have a : vacant x b=false := by
    have z := h.center.e
    simp [empty,o] at z
    exact z
  have r : localPair x b=true := by
    have z := h.center.r
    simp [stay,o] at z
    exact z
  refine ⟨v,h.correct,?_,?_,gone (evenHere (d.1 13 (by decide)).1 (by decide)) (removed w (.inr rfl)),d,f⟩
  · unfold head at u
    unfold odd at o
    unfold vacant at a
    unfold localPair at r
    apply two <;> simp [odd,head,vacant,localPair,Sentry.flip,Tower.trial,o,u,v,a,r]
  apply zero (oddHere (d.1 11 (by decide)).1 (by decide))
  · rw [head,show b+6=b+1+↑(5:Nat) by omega,←g 5 (by decide)]
    rfl
  have w := g 4 (by decide)
  rw [show b+1+↑(4:Nat)=b+5 by omega] at w
  exact w.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
