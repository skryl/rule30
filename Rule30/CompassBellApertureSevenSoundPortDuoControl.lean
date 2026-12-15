import Rule30.CompassBellApertureSevenSoundPortDuoVeto

/-!
Controls at the same space-time coordinates in other runs. The
later edits that prevent the slow alarm leave the fast alarm
unchanged, even with identical bits at both candidate sites.
The early coordinate alone does not certify emptiness either.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell

def Stable (x : Row) (t : Nat) (p : Int) :=
  let y := flipCell (run x t) p
  (∀u<207-t,face (run y u)=beat (t+u)) ∧ alarmBit.fires (run y (207-t))

private def hits (_ w : Nat) := w.testBit 0
private def checkSame (i k t w : Nat) := Canal.inspect hits k t (w ^^^ 2^i)

private theorem stable {i t k z : Nat} (e : t+k=206)
    (h : Canal.inspect (checkSame i k) t 0 z=true) :
    Stable (Canal.lay 0 0 z) t (0+1+↑i) := by
  obtain ⟨_,w,o,f⟩ := Canal.inspected h 0
  rw [Stable,f,Canal.complement,Nat.zero_add]
  rw [Nat.zero_add] at o
  obtain ⟨g,r,u,v⟩ := Canal.inspected (ok:=hits) (k:=k) o 0
  have a : Watched.alarm.fires (run (Canal.lay 0 t (w ^^^ 2^i)) k) := by
    rw [Canal.atZero,Canal.hit,g.2.current,e,v,Canal.top]
    exact ⟨rfl,u⟩
  rw [show 207-t=k+1 by omega]
  constructor
  · intro n l
    by_cases p : n<k
    · exact normal (g.1 n p).1
    rw [show n=k by omega]
    exact normal g.2
  exact (alarmBit_iff _).mpr (disturbed g.2 a (by omega))

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem retained :
    Stable (physical false false) 66 93 ∧ Stable (physical false false) 114 133 :=
  ⟨stable (t:=66) (k:=140) (i:=92) (z:=payload false false) rfl (by decide +kernel),
    stable (t:=114) (k:=92) (i:=132) (z:=payload false false) rfl (by decide +kernel)⟩

theorem indistinct (a : Bool) :
    let x := physical a false
    run x 6 32=true ∧ run x 66 93=false ∧ run x 114 133=true := by
  have u := (top a false).run 6 25
  have v := (top a false).run 66 26
  have w := (top a false).run 114 18
  refine ⟨u.trans ?_,v.trans ?_,w.trans ?_⟩
  all_goals cases a <;> decide +kernel

theorem decoy :
    let c := clock false true
    c.tap 5=26 ∧ c.parse (c.row 3) 3 [true]=true ∧
    run c.x 6 32=true ∧ run c.x 114 133=true ∧ Rings c.x := by
  have u := (top false true).run 6 25
  have w := (top false true).run 114 18
  exact ⟨locate false true 5 25 (by decide +kernel),(nextHead false true).2.1,
    u.trans (by decide +kernel),w.trans (by decide +kernel),(ongoing false).2.1⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
