import Rule30.CompassBellCrestTempoFieldCarryLiltReady

/-! Exclude the primer on both input values and all four diagnostics.
All intervening raw ticks then agree up to the first Guard difference. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Peal (atTurn deck Start)

variable {w : Word} {n i t : Nat} {x : Row} {b : Bool}

theorem wave (b : Bool) : ∀j : Fin 44,Oak.wave b j.val=Oak.wave false j.val := by
  cases b <;> decide +kernel

theorem finish (b : Bool) {i : Nat} (l : 1090≤i) (u : i<1100) :
    (history b).testBit i=(history false).testBit i := by
  have g := congrArg (fun v : Nat => v.testBit (i-1090)) (shared b)
  dsimp only at g
  rwa [cutBit _ _ (by omega),cutBit _ _ (by omega),show 1090+(i-1090)=i by omega] at g

theorem ready.same (h : ready x n b) (e f : Bool)
    (l : period*atTurn n+8604≤t) (u : t<clock n) :
    Tap.trace x (atTurn n) e f t Oak.station=background t Oak.station := by
  by_cases z : t<period*atTurn n+8614
  · let j := t-(period*atTurn n+7514)
    have p : 1090≤j ∧ j<1100 := by unfold j;omega
    rw [show t=period*atTurn n+7514+j by unfold j;omega,h.primer _ _ p.2,finish _ p.1 p.2]
    have g := (base n).primer false false p.2
    rw [original] at g
    exact g.symm
  obtain ⟨m,q,_,_⟩ := h.1
  by_cases p : t<Recur.anchor (atTurn n)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt z)
    exact stable q (Choral.loaded []).1 _ _ _ (by unfold Recur.anchor at *;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  have a : j<44 := by unfold clock pulse Recur.anchor at u;omega
  have g := Tap.diagnostic q (atTurn n) e f (atTurn n) j (by omega)
  have r := Choral.signals [] (atTurn n) j (by omega)
  rw [wave _ ⟨j,a⟩] at g r
  exact g.trans r.symm

theorem ready.cover (h : ready x n b) (e f : Bool) (u : t<clock n) :
    hears (Tap.trace x (atTurn n) e f) t ↔ hears background t := by
  by_cases l : t<period*atTurn n+7830
  · apply congruent
    intro i a
    rw [Tap.earlier _ _ (by omega)]
    exact h.2 _ (by omega)
  by_cases p : t<period*atTurn n+8614
  · have g := (base n).absent false false (Nat.le_of_not_lt l) p
    rw [original] at g
    exact iff_of_false (h.absent _ _ (Nat.le_of_not_lt l) p) g
  exact congruent (fun i a => h.same e f (by omega) (by omega))

theorem ready.read (h : ready x n b) (e f : Bool) :
    hears (Tap.trace x (atTurn n) e f) (clock n) ↔ Recur.flip b e f=false := by
  obtain ⟨m,q,p,u⟩ := h.1
  rw [clock,pulseAt (Tap.diagnostic q _ _ _),amended,if_neg (by omega),emits,Recur.state,p,u]
  cases b <;> rfl

theorem beat (n : Nat) : hears background (clock n) := by
  have g := (base n).read false false
  rw [original] at g
  exact g.mpr rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
