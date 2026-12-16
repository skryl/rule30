import Rule30.PentaSpliceBellRelation
import Rule30.PentaSpliceBellCode

/-! One fixed spatial detector and the corresponding stationary
heartbeat work for every program in this register family. The
simulation guards every intermediate physical tick. -/
namespace Rule30.Penta.Splice.Bell.Tag
open Rotor.Front.Pair.Compass.Queue.Flare
open CTS (Config halted)
set_option Elab.async false
variable {u : Program} {x : Row} {k r m i : Nat} {d : Bool}

private def Advance (u : Program) (c : Config (program u)) (x : Row) :=
  ∃t : Nat,0<t ∧ Rel u (CTS.next c) (run x t) ∧
    ∀j<t,¬Prefix.alarm.fires (run x j)

theorem waiting (h : Ready x u d) (l : k+i≤delay u.length) :
    ∀j<i,¬Prefix.alarm.fires (run (run x k) j) := by
  intro j e
  rw [←run_add,Prefix.fires]
  exact (Pin.ready _).waiting (send h).1 _ (by omega)

private theorem again {c : Config (program u)} (h : Resting x)
    (l : k<i) (e : Rel u (CTS.next c) (run x i)) : Advance u c (run x k) := by
  refine ⟨i-k,by omega,?_,?_⟩
  · rwa [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
  intro j _ g
  rw [←run_add,Prefix.fires] at g
  exact h.1 ⟨_,g⟩

private theorem terminal (h : Ready x u d) :
    Advance u (CTS.next (stage u u.length (saved u u.length d))) (run x (65*u.length+1)) := by
  rw [lastSaved]
  cases c : stateAt u d
  · apply again (rest h c) (startLater u.length u)
    rw [endStep,if_neg (by decide)]
    exact .again (rest h c) (Nat.le_refl _)
  refine ⟨1,by decide,?_,waiting h (by unfold delay;omega)⟩
  rw [endStep,if_pos rfl,←run_add]
  apply Rel.empty
  obtain ⟨w,g⟩ := send h
  have q := Pin.trigger (Pin.ready _) w (g.trans c)
  refine ⟨delay u.length+2*(port u.length).toNat-2-(65*u.length+1+1),?_⟩
  rw [←run_add,Nat.add_sub_of_le (by unfold delay;omega)]
  exact q.1

theorem advance {c : Config (program u)} (z : Rel u c x) (e : ¬halted c) :
    ∃t : Nat,0<t ∧ Rel u (CTS.next c) (run x t) ∧
      ∀j<t,¬Prefix.alarm.fires (run x j) := by
  cases z with
  | @even y d k h l =>
    exact ⟨1,by decide,by rw [←run_add];exact .odd h l,waiting h (by unfold delay;omega)⟩
  | @odd y d k h l =>
    rcases Nat.eq_or_lt_of_le l with rfl|g
    · exact terminal h
    refine ⟨64,by decide,?_,waiting h (by unfold delay;omega)⟩
    rw [←run_add,show 65*k+1+64=65*(k+1) by omega,pairStep g,←savedStep g]
    exact .even h g
  | empty => exact False.elim (e rfl)
  | @again y m r h l =>
    cases r
    · apply again h (retryLater m 0 (last u))
      rw [retryEnd]
      exact .again h (Nat.le_refl _)
    next r =>
      apply again h (retryLater m (r+1) r)
      rw [retryStep l]
      exact .again h (by omega)

def simulation (u : Program) : Simulation (@CTS.next (program u)) CTS.halted Prefix.alarm where
  Rel := Rel u
  finish := finish
  advance := advance

theorem initialized (h : Ready x u d) : Rel u (source u d) x := by
  rw [source,←start]
  exact .even h (Nat.zero_le _)

theorem linked (h : Ready x u d) :
    Halts CTS.next CTS.halted (source u d) ↔ Column.detects x := by
  have q := (simulation u).correct (initialized h)
  rw [q,Prefix.hears,Column.equivalence ((Pin.ready _).ready (send h).1)]

theorem classification (u : Program) (d : Bool) :
    Halts CTS.next CTS.halted (source u d) ↔ stateAt u d=true := by
  rw [linked (x:=row u d) (ready u d _),(autonomous u d).1]

theorem compiled (u : Program) (d : Bool) :
    let x := code.row (word u d)
    Rel u (source u d) x ∧
    (Halts CTS.next CTS.halted (source u d) ↔ Prefix.alarm.eventually x) ∧
    (Halts CTS.next CTS.halted (source u d) ↔ Column.detects x) ∧
    Pin.Passage.Verdict (fun v => run x v 2) (stateAt u d) (due u.length) := by
  rw [encoded]
  have h : Ready (row u d) u d := ready _ _ _
  exact ⟨initialized h,(simulation u).correct (initialized h),linked h,record h⟩

theorem diagnostic (f : Schedule) (h : Ready x u d) :
    Halts CTS.next CTS.halted (source (tune f u) d) ↔
      sounds (history x u.length f u.length) := by
  rw [classification,detects f h]

end Rule30.Penta.Splice.Bell.Tag
