import Rule30.PentaTollSource

/-! An actual local report after the successful command and on
every pass thereafter. The same station keeps checking even when
the source never terminates. -/
namespace Rule30.Penta.Toll.Source
open Rule30.Penta.Splice.Chime (Source)
open Rule30.Penta.Splice.Signal (mode)
open HiddenTile.Holly.Home (period)
open CTS (halted)
set_option Elab.async false
variable {u : Source} {d : Bool} {i j : Nat}

theorem vertical (u : Source) (d : Bool) (t : Nat) :
    heard (board u d) t ↔ ∃k,t=anchor k ∧ halted (u.atStep d (2*(k+1))) := by
  rw [(start u d).vertical (runs u d)]
  simp only [dead]

theorem spatial (u : Source) (d : Bool) (t : Nat) :
    plate.fires (run (board u d) t) ↔ ∃k,t=anchor k ∧ halted (u.atStep d (2*(k+1))) := by
  rw [(start u d).spatial (runs u d)]
  simp only [dead]

theorem rings (u : Source) (d : Bool) (i : Nat) :
    plate.fires (run (board u d) (anchor i)) ↔ halted (u.atStep d (2*(i+1))) := by
  rw [spatial]
  constructor
  · rintro ⟨k,q,h⟩
    rw [show i=k by unfold anchor period at q;omega]
    exact h
  exact fun h => ⟨i,rfl,h⟩

theorem pulse (u : Source) (d : Bool) (i : Nat) :
    run (board u d) (mark i) (-5590)=false ↔ halted (u.atStep d (2*(i+1))) := by
  rw [(start u d).pulse (runs u d),←dead]
  simp

theorem offer (h : u.Clear d i) :
    plate.fires (run (board u d) (anchor i)) ↔
      u.test (mode u i,run (board u d) (period*i+143) (-64))=true := by
  rw [rings,u.empty,(read h).2.2.2.1]
  change _ ↔ u.ring d i=true
  constructor
  · rintro ⟨k,g,v⟩
    by_cases e : k=i
    · subst k;exact v
    rw [h k (by omega)] at v
    contradiction
  exact fun v => ⟨i,by omega,v⟩

theorem persists (h : halted (u.atStep d i)) (g : i≤j) : halted (u.atStep d j) := by
  induction j with
  | zero => rw [show 0=i by omega];exact h
  | succ j ih =>
    by_cases e : i=j+1
    · rwa [←e]
    exact Splice.Chime.Source.stopped (ih (by omega))

theorem recurrent (u : Source) (d : Bool) :
    Halts CTS.next halted (u.start d) ↔
      ∀n,∃t,n≤t ∧ plate.fires (run (board u d) t) := by
  constructor
  · rintro ⟨j,h⟩ n
    refine ⟨anchor (j+n),by unfold anchor period;omega,(rings ..).mpr ?_⟩
    exact persists (i:=j) h (by omega)
  intro h
  obtain ⟨t,_,g⟩ := h 0
  obtain ⟨k,_,z⟩ := (spatial ..).mp g
  exact ⟨2*(k+1),z⟩

theorem detects (u : Source) (d : Bool) :
    Halts CTS.next halted (u.start d) ↔ ∃t,heard (board u d) t := by
  constructor
  · intro h
    obtain ⟨t,_,q⟩ := (recurrent ..).mp h 0
    exact ⟨t,(vertical ..).mpr ((spatial ..).mp q)⟩
  rintro ⟨t,q⟩
  obtain ⟨k,_,z⟩ := (vertical ..).mp q
  exact ⟨2*(k+1),z⟩

theorem compiled (u : Source) (d : Bool) :
    let x := (encoding u).row [d]
    (Halts CTS.next halted (u.start d) ↔ ∃t,heard x t) ∧
    (Halts CTS.next halted (u.start d) ↔ ∀n,∃t,n≤t ∧ plate.fires (run x t)) ∧
    (∀t,heard x t ↔ plate.fires (run x t)) ∧
    (∀i,run x (mark i) (-5590)=false ↔ halted (u.atStep d (2*(i+1)))) ∧
    (∀i,u.Clear d i →
      (u.atStep d (2*i)).tape.head?=some (run x (period*i) 7) ∧
      (u.atStep d (2*i+1)).tape.head?=some (run x (period*i+1) 6) ∧
      (plate.fires (run x (anchor i)) ↔ u.test (mode u i,run x (period*i+143) (-64))=true)) := by
  rw [built]
  refine ⟨detects u d,recurrent u d,fun t => (vertical ..).trans (spatial ..).symm,
    pulse u d,fun _ h => ⟨(heads h).1,(heads h).2,offer h⟩⟩

end Rule30.Penta.Toll.Source
