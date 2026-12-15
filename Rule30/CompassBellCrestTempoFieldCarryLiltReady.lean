import Rule30.CompassBellCrestTempoFieldCarryLiltClock

/-! Both the quiet and first marked contacts have the required high selector.
The western leading edge fixes the earliest raw primer discrepancy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Peal (atTurn deck Start)

def ready (x : Row) (n : Nat) (b : Bool) :=
  (∃m : Menu,Choral.Loaded m 0 x ∧ Recur.state m (x 0) (atTurn n)=true ∧ m (atTurn n)=b) ∧
  ∀i<period*atTurn n+7830,run x i Oak.station=background i Oak.station

variable {w : Word} {n i t : Nat} {x : Row} {b : Bool}

theorem active (h : Start w n) : ready (programRow w) n true := by
  obtain ⟨p,q⟩ := Choral.loaded (deck w)
  refine ⟨⟨Chime.menu (deck w),p,?_,h.high.2⟩,?_⟩
  · rw [programRow,q]
    exact h.high.1
  have g := Choral.leading h.before h.changed false
  exact (g.firstAt (t:=period*atTurn n+7830) (site:=Oak.station)
    (by unfold Choral.place Oak.station;omega)).before

theorem base (n : Nat) : ready Choral.quiet n false := by
  obtain ⟨p,q⟩ := Choral.loaded []
  refine ⟨⟨Chime.menu [],p,?_,?_⟩,fun _ _ => rfl⟩
  · rw [Choral.quiet,q]
    change Chime.current [] (atTurn n)=true
    rw [←(Tap.entry n).selector _ (by omega)]
    exact (Tap.entry n).high.1
  rw [Peal.ticked,Chime.tick,show atTurn n%3=2 by unfold atTurn;omega]
  rfl

theorem ready.primer (h : ready x n b) (e f : Bool) (l : i<1100) :
    Tap.trace x (atTurn n) e f (period*atTurn n+7514+i) Oak.station=(history b).testBit i := by
  obtain ⟨m,u,p,r⟩ := h.1
  obtain ⟨v,a⟩ := u.live (atTurn n)
  rw [Tap.earlier _ _ (by omega),Nat.add_assoc,run_add,←r]
  exact samples v.covered (a.trans p) l

theorem excludes (b : Bool) (i : Nat) (l : 306≤i) (u : i<1090) :
    ¬∀j<11,(history b).testBit (i+j)=key.testBit j := by
  intro e
  have g := absent b ⟨i-306,by omega⟩
  rw [show 306+(⟨i-306,by omega⟩ : Fin 784).val=i by simp;omega] at g
  apply g
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases p : j<11
  · rw [cutBit _ _ p,e _ p]
  rw [cut,Nat.testBit_mod_two_pow,show key=key%2^11 by decide,Nat.testBit_mod_two_pow]
  simp [p]

theorem ready.absent (h : ready x n b) (e f : Bool)
    (l : period*atTurn n+7830≤t) (u : t<period*atTurn n+8614) :
    ¬hears (Tap.trace x (atTurn n) e f) t := by
  let i := t-(period*atTurn n+7524)
  intro g
  apply excludes b i (by unfold i;omega) (by unfold i;omega)
  intro j z
  rw [←h.primer e f (by unfold i;omega),
      show period*atTurn n+7514+(i+j)=t-10+j by unfold i;omega]
  exact g j z

theorem original (x : Row) (k : Nat) : Tap.trace x k false false=run x :=
  funext (Tap.none _ _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
