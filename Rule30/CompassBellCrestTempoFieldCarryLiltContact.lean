import Rule30.CompassBellCrestTempoFieldCarryLiltEncoding

/-! The toggles land on the two actual raw Queue readings.
The second tap is outside the first tap's one-tick light cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Peal (atTurn Start deck radius)

def contacts (x : Row) (n : Nat) (b : Bool) :=
  let y := run x (Choral.contact n-1)
  Recur.gate x (atTurn n) 0=true ∧ Contacts y (-8614) true b ∧ y (-8577)=false ∧
    (∀e,run (Carry.first y (-8696) e) 1 (-8580)=b)

variable {x : Row} {n : Nat} {b : Bool} {w : Word}

theorem untouched (y : Row) (e : Bool) :
    run (Carry.first y (-8696) e) 1 (-8580)=run y 1 (-8580) := by
  apply light_cone
  intro i _ l
  cases e
  · rfl
  rw [Carry.first,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
    if_neg (by omega)]

theorem ready.taps (h : ready x n b) : contacts x n b := by
  obtain ⟨m,q,a,r⟩ := h.1
  have u := q.facts (atTurn n)
  dsimp only at u
  have p := (q.live (atTurn n)).2.trans a
  rw [a,r,Choral.second,p] at u
  rw [contacts,show Choral.contact n-1=period*atTurn n+8614 by
    unfold Choral.contact atTurn period;omega]
  refine ⟨p,u.1,u.2.1,fun e => ?_⟩
  have g : run x (period*atTurn n+8614+1) (-8580)=b := u.2.2.1
  rw [untouched,←run_add,g]

theorem retainedTaps (h : Start w n) (d : Nat) :
    contacts (Choral.fixed w d) n true := by
  obtain ⟨g,_,u,v⟩ := (active h).taps
  have l := h.index
  rw [contacts]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Recur.gate,Choral.cone _ _ _ _ (by unfold radius period;omega)]
    exact g
  · have p := Choral.contacts (k:=atTurn n) (w:=w) (d:=d) (by omega)
    rw [h.high.1,h.high.2] at p
    rw [show Choral.contact n-1=period*atTurn n+8614 by
      unfold Choral.contact atTurn period;omega]
    exact p
  · rw [Choral.cone _ _ _ _ (by unfold radius period Choral.contact;unfold atTurn at l;omega)]
    exact u
  intro e
  rw [untouched,←run_add,Choral.cone _ _ _ _ (by
    unfold radius period Choral.contact;unfold atTurn at l;omega),run_add]
  have q := v false
  rw [untouched] at q
  exact q

theorem readings (h : contacts x n b) (e f : Bool) :
    Tap.trace x (atTurn n) e f (Choral.contact n-1) (-8577)=e ∧
      Tap.trace x (atTurn n) e f (Choral.contact n) (-8580)=(b^^f) := by
  obtain ⟨p,_,u,v⟩ := h
  have a : Choral.contact n=period*atTurn n+8614+1 := by
    unfold Choral.contact atTurn period;omega
  rw [a,Nat.add_sub_cancel] at u v
  rw [a,Nat.add_sub_cancel]
  constructor
  · rw [Tap.trace,p,if_neg (by omega),if_pos (by rw [show delay true=1 by rfl];omega),
      Nat.sub_self,run]
    cases e
    · rw [Carry.first,Duo.mark,if_neg (by decide),u]
    rw [Carry.first,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
      if_pos (by decide)]
    exact congrArg Bool.not u
  rw [Tap.trace,p,if_neg (by omega),show delay true=1 by rfl,if_neg (by omega),Nat.sub_self,run]
  cases f
  · rw [Bool.xor_false,Carry.next,Duo.mark,if_neg (by decide),show delay true=1 by rfl]
    exact v e
  rw [Carry.next,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
    if_pos (by decide)]
  rw [Bool.xor_true,show delay true=1 by rfl]
  exact congrArg Bool.not (v e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
