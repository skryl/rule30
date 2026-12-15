import Rule30.CompassBellCrestTempoFieldCarryLiltFirst

/-! One edited contact replaces the masked history for all time on a
single-one experiment. The raw column agrees from the outbound Guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Fir (view)
open Peal (atTurn)

variable {m v : Menu} {e f : Bool} {k t : Nat}

theorem afterReturn (h : Tap.Changes m v k e f) (l : period*(k+1)≤t) :
    Tap.trace (Choral.initial m false) k e f t Oak.station=
      run (Choral.initial v false) t Oak.station := by
  let i := t/period
  let r := t%period
  obtain ⟨u,p⟩ := h.returned (i:=i) (by unfold i period at *;omega) false
  obtain ⟨w,a⟩ := (Choral.activated v false).1.live i
  rw [(Choral.activated _ _).2] at a
  have g := compare u.covered w.covered (p.trans a.symm) (t:=r) (by unfold r period;omega)
  rw [show t=period*i+r by unfold r i period;omega,
    Tap.same _ _ _ _ (by unfold i period at *;omega),run_add]
  exact g

theorem future (h : Tap.Changes m v k e f) (l : Recur.anchor k≤t) :
    Tap.trace (Choral.initial m false) k e f t Oak.station=
      run (Choral.initial v false) t Oak.station := by
  by_cases a : period*(k+1)≤t
  · exact afterReturn h a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have p := Tap.bridge (Choral.activated m false).1 k e f
  rw [(Choral.activated _ _).2,h.program (i:=k+1) (by omega),emits,h.after _ (by omega)] at p
  obtain ⟨q,u⟩ := (Choral.activated v false).1.live k
  have g := q.transmit
  rw [u,(Choral.activated _ _).2] at g
  have d := p.common g (t:=i) (by unfold Recur.anchor period at *;omega)
  rw [Tap.release,Recur.out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
    Recur.gate,Recur.gate,←run_add] at d
  rw [show Recur.anchor k+i=period*k+9182+(2+i) by unfold Recur.anchor;omega,Tap.past,
    show period*k+9182+(2+i)=period*k+(9184+i) by omega]
  exact Classical.byContradiction (fun r => (d.mp r).2 rfl)

theorem exchange (h : Tap.Changes m v k e f) {n : Nat} (l : k=atTurn n)
    {a b : Bool} (p : ready (Choral.initial m false) n a)
    (q : ready (Choral.initial v false) n b) (t : Nat) :
    hears (Tap.trace (Choral.initial m false) k e f) t ↔
      hears (run (Choral.initial v false)) t := by
  subst k
  by_cases u : t<clock n
  · rw [p.cover e f u,←original (Choral.initial v false) (atTurn n),q.cover _ _ u]
  exact congruent (fun i _ => future h (by unfold Recur.anchor clock pulse at *;omega))

theorem suppressed (n : Nat) (h : e≠f) (t : Nat) :
    ¬missed (Tap.trace (Tap.test n) (atTurn n) e f) t := by
  have g := exchange (Tap.edits n h).reverse rfl (active (Tap.entry n)) (base n)
  rintro ⟨u,p⟩
  exact p ((g _).trans ((cadence u).trans (g _).symm))

theorem paired (n : Nat) (e : Bool) (t : Nat) :
    ¬missed (Tap.trace Choral.quiet (atTurn n) e e) t := by
  have g := exchange (Tap.unchanged (Chime.menu []) (atTurn n) e) rfl (base n) (base n)
  rintro ⟨u,p⟩
  exact p ((g _).trans ((cadence u).trans (g _).symm))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
