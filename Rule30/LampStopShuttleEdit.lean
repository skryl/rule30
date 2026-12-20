import Rule30.LampStopShuttleSites

/-!
The new decision at site 7 is written after every raw tape slot.
Its value equals the epoch-three phase bit. A comparison orbit
changing just this cell swaps permanent silence and the entire
periodic train. The ordinary orbit needs no edits or time lookup.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem docked (bs : Word) :
    let y := run (code.row bs) (time bs.length)
    Latched.Program y linker ∧ Has y 1 16 (trit.state (stateBit (!parity bs))) := by
  have a := TritLatch.terminal (controls loader bs) (carries _ _) (approaches _ (prepared _ _))
  have e := (loaded bs).endState
  rw [full,Nat.zero_add,terminal] at e
  have r := e.reg
  rw [Loom.center,Nat.sub_self,show origin 0=1 by rfl] at r
  simp only [loader,full] at a
  exact ⟨a,r⟩

theorem generated (bs : Word) :
    let x := code.row bs
    let t := time bs.length
    run x t 7=false ∧ run x (t+1) 7=false ∧ run x (t+2) 7=parity bs ∧
      (run x (t+2) 7=false ↔ Halts CTS.next CTS.halted (source bs)) := by
  obtain ⟨p,h⟩ := docked bs
  have u := Loom.generate p h
  rw [Bool.not_not] at u
  dsimp only
  rw [run_add (code.row bs) (time bs.length) 1,run_add (code.row bs) (time bs.length) 2]
  rw [show ∀ y : Row,run y 1=step y from fun _ => rfl]
  refine ⟨u.1,u.2.1,u.2.2,?_⟩
  rw [u.2.2,parity,decide_eq_false_iff_not,halts]
  omega

theorem flipTrain (bs : Word) (t : Nat) :
    pulse.fires (Loom.comparison (code.row bs) (time bs.length) t) ↔
      date bs.length≤t ∧ (t-date bs.length)%17=0 ∧ ¬Halts CTS.next CTS.halted (source bs) := by
  rw [Loom.comparison]
  by_cases e : t<time bs.length+2
  · rw [if_pos e,train]
    simp [show ¬date bs.length≤t by unfold date;omega]
  obtain ⟨p,h⟩ := docked bs
  rw [if_neg e,run_add _ _ 2,Loom.switched p h,Nat.sub_sub,
    show time bs.length+2+19=date bs.length by unfold date;omega,
    show 19≤t-(time bs.length+2) ↔ date bs.length≤t by unfold date;omega,
    Bool.not_eq_false',parity,decide_eq_true_eq,halts,
    show bs.count false%2=0 ↔ ¬bs.count false%2=1 by omega]

theorem reversal (bs : Word) :
    (∃ t,pulse.fires (Loom.comparison (code.row bs) (time bs.length) t)) ↔
      ¬pulse.eventually (code.row bs) := by
  rw [detects]
  constructor
  · rintro ⟨t,h⟩
    exact ((flipTrain _ _).mp h).2.2
  exact fun h => ⟨date bs.length,(flipTrain _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem result (bs : Word) :
    let x := code.row bs
    let m := width bs.length
    let c := source bs
    (∀ e≤3,(if e=3 then final x m bs.length else projection (run x (age e)) m bs.length e)=
      iterateSource CTS.next c (Code.elapsed c e)) ∧
    (∀ t,pulse.fires (run x t) ↔ date bs.length≤t ∧
      (t-date bs.length)%17=0 ∧ Halts CTS.next CTS.halted c) ∧
    (pulse.eventually x ↔ Halts CTS.next CTS.halted c) ∧
    (∀ sites : List Int,sites.length<bs.length →
      ∃ cs : Word,cs.length=bs.length ∧ (∀ i∈sites,x i=code.row cs i) ∧
        (pulse.eventually (code.row cs) ↔ ¬pulse.eventually x)) :=
  ⟨all bs,train bs,detects bs,probes bs⟩

end Rule30.LampStop.Shuttle
