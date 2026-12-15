import Rule30.CompassBellCrestTempoFieldCarryHeadsTap

/-! Every single change to the two first-date inputs or to the
seven-cell phase reading reverses the oscillator verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity Touch job)

variable {x : Row} {n t : Nat} {j : Int} {v : List Card} {q a b : Bool}

theorem endAt (h : Touch x n t j v q a b) (g e : Bool) :
    End (run (rewrite x (t-delay a) j g e) (1668*n-(t-delay a))) n
      (eval v ((job q b).output (a^^e))) := by
  have z := (advance h g e).finish
  obtain ⟨_,p,d,l,_⟩ := h
  rwa [←run_add,show 568+time v=1668*n-(t-delay a) by omega] at z

theorem clock (h : Touch x n t j v q a b) (g e : Bool) :
    FieldBeat.clock (replay x (t-delay a) j g e) (dateAt n)
      (eval v ((job q b).output (a^^e))) := by
  have ordinary := endAt h g false
  have edited := endAt h g e
  obtain ⟨l,p,r,d,_⟩ := h
  have ht : t-delay a≤1668*n := by omega
  rw [rewrite,Duo.mark,if_neg (by decide),←run_add,Nat.add_sub_of_le ht] at ordinary
  apply full ordinary edited
  · intro i hi
    rw [replay]
    split
    · rfl
    rw [rewrite,Duo.remote _ _ _ _ (by rw [l,tap,slot,tapPosition];split <;> omega),
      ←run_add,Nat.add_sub_of_le (by omega)]
  intro i
  rw [replay,if_neg (by omega),←run_add,show 1668*n+i-(t-delay a)=1668*n-(t-delay a)+i by omega]

theorem dataClock (u v : Word) (b g e : Bool) :
    let w := u++b::v
    FieldBeat.clock (replay (seed w) (stamp w (command w u)) (spot w u) g e)
      (deadline w) (parity w^^e) := by
  have h := clock (dataTouch u v b) g e
  change FieldBeat.clock _ _ (eval (Phase.remaining v) ((Phase.toggle b).output _)) at h
  rw [Phase.left,Phase.xor,Phase.copied,Nat.add_sub_cancel,←(hits u v b).1] at h
  exact h

theorem probeClock (w : Word) (g e : Bool) :
    FieldBeat.clock (replay (seed w) (stamp w (command w w+3)) (spot w w) g e)
      (deadline w) (parity w^^e) := by
  have h := clock (lastTouch w) g e
  change FieldBeat.clock _ _ (eval [] (Phase.last.output _)) at h
  rw [eval,Phase.test,Nat.add_sub_cancel,←(sentinel w).1] at h
  exact h

theorem dataPhase (u v : Word) (b e : Bool) :
    let w := u++b::v
    FieldBeat.clock (Phase.logAt (seed w) (stamp w (command w u+1)) (spot w u) e)
      (deadline w) (parity w^^e) := by
  have h := (dataTouch u v b).clock e
  change FieldBeat.clock _ _ (eval (Phase.remaining v) ((Phase.toggle b).output _)) at h
  rw [Phase.left,Phase.xor,Phase.copied,←(hits u v b).2] at h
  exact h

theorem probePhase (w : Word) (e : Bool) :
    FieldBeat.clock (Phase.logAt (seed w) (stamp w (probe w)) (spot w w) e)
      (deadline w) (parity w^^e) := by
  have h := (lastTouch w).clock e
  change FieldBeat.clock _ _ (eval [] (Phase.last.output _)) at h
  rw [eval,Phase.test,←(sentinel w).2] at h
  exact h

theorem repeater (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (seed w) i ↔
      marker (scene w (probe w)) (spot w w) ∧ i=deadline w := by
  rw [alarm,terminalRead,(checkPath w).1,testTerminal,marked]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
