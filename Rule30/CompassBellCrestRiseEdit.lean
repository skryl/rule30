import Rule30.CompassBellCrestRisePin

/-!
Extend the intervention argument to the actual archived row.
Only site 2 changes. Each intervention is a separate experiment.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Watched (alarm)
open Watched.Control (First input probe)
open Watched.Control.Store (packet)

variable {u : Stream} {d : Nat}

private theorem edited (u : Stream) (w : Word) (T t : Nat) (b : Bool) :
    let x := run (board u w) T
    let y := run (finite u (copy u w (T+t))) T
    alarm.fires (run (set x b) t) ↔ alarm.fires (run (set y b) t) := by
  intro x y
  have e (j : Int) (l : j≤1) : run (set x b) t j=run (set y b) t j := by
    apply light_cone
    intro i _ h
    rw [set,set]
    split
    · rfl
    exact light_cone (fun k _ a => finiteEq u w _ _ (by omega))
  rw [Watched.alarm_iff,Watched.alarm_iff,e 0 (by decide),e 1 (by decide)]

theorem diagnostic (l : Live u d) (m : u.length=d+1) (w : Word) :
    let x := run (board u w) (400*d+300)
    ¬alarm.eventually (set x false) ∧ First (set x true) 1 := by
  have g (t : Nat) (b : Bool) :
      ∃ z,alarm.fires (run (set (run (board u w) (400*d+300)) b) t) ↔
        alarm.fires (run (finalTest (put z b)) t) := by
    have r := edited u w (400*d+300) t b
    dsimp only at r
    obtain ⟨z,e⟩ := terminal (fresh _ w (400*d+300+t)).lock l m
    rw [e,finalTest,changed] at r
    exact ⟨z,r⟩
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨z,e⟩ := g t false
    exact reject (atZero z false) ⟨t,e.mp h⟩
  constructor
  · obtain ⟨z,e⟩ := g 1 true
    exact e.mpr (accept (atZero z true)).1
  intro t a h
  obtain ⟨z,e⟩ := g t true
  exact (accept (atZero z true)).2 t a (e.mp h)

private theorem lastLow {x : Nat} (h : Watched.Control.Store.Held x false)
    (l : Live u d) (m : u.length≤d) : run (finite u x) (400*d+300) 2=false := by
  induction u generalizing d x with
  | nil =>
    obtain ⟨_,b,g⟩ := finish h
    obtain ⟨_,t,r⟩ := cycle b (24+40*d)
    rw [show 400*d+300=60+10*(24+40*d) by omega]
    exact (congrArg (fun s : Row => s 2) (g.trans r).eq).trans (low t)
  | cons z u ih =>
    cases d with
    | zero => simp at m
    | succ d =>
      have a := (peel z u d).mp l
      obtain ⟨y,b,g⟩ := Aperture.Digits.Xor.pass (bundle z) (plan u) h.lock (Nat.le_refl 4) a.1
      have e : run (finite (z::u) x) 400=finite u y := g.eq
      rw [show 400*(d+1)+300=400+(400*d+300) by omega,run_add,e]
      exact ih b a.2 (by simpa using m)

theorem exhausted (v : u≠[]) (l : Live u d) (m : u.length≤d) (w : Word) :
    run (board u w) (400*d+300) 2=false := by
  cases u with
  | nil => contradiction
  | cons z u =>
    cases d with
    | zero => simp at m
    | succ d =>
      rw [same _ _ (Nat.le_refl _) (by decide)]
      have a := (peel z u d).mp l
      let x := copy (z::u) w (400*(d+1)+300)
      obtain ⟨y,b,g⟩ := Aperture.Digits.Xor.pass (bundle z) (plan u)
        (fresh (z::u) w (400*(d+1)+300)).lock (Nat.le_refl 4) a.1
      have e : run (finite (z::u) x) 400=finite u y := g.eq
      change run (finite (z::u) x) _ _=_
      rw [show 400*(d+1)+300=400+(400*d+300) by omega,run_add,e]
      exact lastLow b a.2 (by simpa using m)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
