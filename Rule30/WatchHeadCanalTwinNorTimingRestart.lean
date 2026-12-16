import Rule30.WatchHeadCanalTwinNorTimingProgram

/-! Replace either or both live cells at any completed station.
The same earlier orbit is retained for the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan
open Twin (Bits)
open Write (Program eval)
open Meter.Thirteen
set_option Elab.async false

def replay (x : Row) (d : Int) (j : Nat) (w : Bits) :=
  Meter.splice (run x) (Write.duration j)
    (replace (run x (Write.duration j)) (Write.site d j) w)

theorem resumed {x a : Row} {p q : Two.Data} {t j k n : Nat}
    (u : Dial.Start (run x t) (Tempo.station n) p) (w : Tempo.Room (t+164) n)
    (v : Dial.Start (run a k) (Tempo.station n) q) (l : t=j+k) :
    Dial.Executes (Meter.splice (run x) j a) t n q := by
  have r := Trip.emit v
  rw [←run_add] at r
  have b := Trip.amend (Dial.delivery u w) (show t+164=j+(k+164) by omega) r
  apply Dial.execute _ _ b
  · rw [l,Meter.splice.right];exact v
  intro i
  rw [l,Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]

theorem restart (p q : Program) (z w : Bits) (e : Row) (m : Nat) :
    let k := (p++q).length
    let d := start k m
    let x := install (p++q) z e m
    let y := replay x d p.length w
    Loaded (y (Write.duration p.length)) (Write.site d p.length) (outlet k m) q w ∧
    Dial.Executes y (Write.duration k) (links k m) (Dial.input (eval q w)) := by
  have h := ((mounted (p++q) z e m).follow (p:=p) (q:=q)).change w
  have l : Write.site (start (p++q).length m) p.length=
      base (p++q).length m+95+99*↑q.length := by
    rw [Write.site,start,List.length_append];omega
  have g : Write.duration (p++q).length=Write.duration p.length+Write.duration q.length := by
    rw [List.length_append];unfold Write.duration;omega
  constructor
  · rw [replay,Meter.splice.same];exact h
  rw [l] at h
  have v := h.finish
  rw [←l] at v
  exact resumed (launch _ _ _ _) (Tempo.space _ _) v g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
