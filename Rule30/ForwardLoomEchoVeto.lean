import Rule30.ForwardLoomEchoResult

/-! A diagnostic change to the true empty cell restores both sites
of the interruptible oscillator throughout the edited history. -/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Quick.Seven.Library.Steer.Back (repair restore)
open Spark.Gate (patched)

theorem restoreOne {x : Row} {t a : Nat} (h : Cadence.Window x t a)
    (e : run x t (Key.tap a)=true) (u : Nat) :
    let y := Copy.flip (run x t) (Key.tap a)
    patched x y t u 1=bit (47+39*↑u+(1-site 0)) := by
  let y := Copy.flip (run x t) (Key.tap a)
  have f : Key.Open y a true := Key.preserved h.openAt
    (fun i l => by unfold y;rw [Copy.flip,if_neg (by omega)])
  have g : y (Key.tap a)=false := by rw [show y=Copy.flip _ _ from rfl,Copy.flip,if_pos rfl,e];rfl
  let z := repair x t (Key.tap a) y
  have p : run z t=y := (restore (x:=x) (r:=Key.tap a) (t:=t) (y:=y)
    (fun i l => by unfold y;rw [Copy.flip,if_neg (by omega)])).1
  have b : Cadence.Window z t a := ⟨by rw [p];exact f,h.far,h.phase⟩
  have r : ¬rings z := by rw [b.signal,p,g];decide
  dsimp only [patched]
  split
  · exact one h.armed (h.high e) (by unfold Cadence.miss;omega)
  change run y (u-t) 1=_
  rw [←p,←run_add,Nat.add_sub_of_le (by omega)]
  exact idle b.armed r 1 (by decide) u

theorem restored {x : Row} {t a : Nat} (q : Cadence.Window x t a)
    (e : run x t (Key.tap a)=true) :
    let y := Copy.flip (run x t) (Key.tap a)
    let sample (u : Nat) := patched x y t u
    ∀ u, sample (u+11) 1=sample u 1 ∧ sample (u+11) 2=sample u 2 := by
  intro y sample u
  constructor
  · have p : bit (47+39*↑(u+11:Nat)+(1-site 0))=bit (47+39*↑u+(1-site 0)) :=
      same (by omega)
    exact (restoreOne q e (u+11)).trans (p.trans (restoreOne q e u).symm)
  have p : Column.Heartbeat.pulse (u+11)=Column.Heartbeat.pulse u := by
    unfold Column.Heartbeat.pulse;rw [show (u+11)%11=u%11 by omega]
  have two' := (q.veto e).2
  exact (two' (u+11)).trans (p.trans (two' u).symm)

theorem veto {n b c z : Nat} {w : Word} (h : Spool.Valid n b z w) (l : c≤n) (a : b≤c) :
    let v := Spool.input n b c z w
    let sample (u : Nat) := patched (Spool.code.row v) (Spool.edit n v) (Spool.ticks n v) u
    ∀ u, sample (u+11) 1=sample u 1 ∧ sample (u+11) 2=sample u 2 :=
  restored (h.past l).window ((Spool.contact h l).mpr a)

end Rule30.ForwardLoom.Echo
