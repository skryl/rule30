import Rule30.CompassBellCrestFocusSustain

/-!
In a pulse which has traversed at least one complete station the
final command has a fixed prefix. Read the original crossing
certificate at an intermediate tick, before the new station fires.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

theorem stageAt {x : Row} {b : Int} {t i : Nat} {d : Stage} {ds : List Stage}
    (h : Lower x b t) (p : d.holds x b) (q : check t d ds=true)
    (l : i<ds.length) : ds[i].holds (run x (i+1)) b := by
  induction ds generalizing i x t d with
  | nil => simp at l
  | cons e es ih =>
    rw [check,Bool.and_eq_true] at q
    obtain ⟨_,f,k⟩ := Stage.advance h p q.1
    cases i with
    | zero => exact k
    | succ i =>
      rw [List.getElem_cons_succ,show i+1+1=1+(i+1) by omega,run_add]
      exact ih f k q.2 (by simp at l;omega)

set_option maxRecDepth 4096 in
theorem Pulse.onset {x : Row} {b : Int} (p : Pulse x b) :
    Has (run x 118) (b-41+1) 19 0x405f4 := by
  have z := stageAt p.1.west p.ready crossed (i:=117) (by rw [width];decide)
  obtain ⟨v,l,g⟩ := z
  have e : ∀ u∈crossing[117].free,Packet.agree 19 (crossing[117].val u) 0x405f4=true := by
    decide +kernel
  exact g.replace (by decide +kernel) (e _ l)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port increasing separated top synchronized)
open Packet

variable {a : Bank} {j : Nat}

theorem distant (p : a.hit) : 0<second a := by
  have h : 0<a.h := by
    have b := a.bound
    by_cases e : a.h=0
    · rw [e,show Bell.Crest.Scan.Split.Grid.Series.top 0=0 by decide] at b
      unfold Bank.hit at p
      omega
    omega
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (separated h)
    (increasing _ (Nat.zero_le a.index)))

theorem launch (p : a.hit) : Pulse (run (layout a) 206) (origin (second a)) := by
  have r := (order a).mpr p
  have h := front (m:=first a) (active a).1 (active a).2
  have g := earliest .gt (first a) (second a)
  rw [show min (first a) (second a)=second a by omega] at h g
  apply (depart r).copy
  intro i l
  rw [←g.after 206 i (by omega)]
  exact h.after 206 _ (by omega)

theorem onset (p : a.hit) : Has (scene a a.testAt) 1 19 0x405f4 := by
  have r := distant p
  have h := ((launch p).arrival (13*second a-1)).2.onset
  rw [show origin (second a)-41*↑(13*second a-1:Nat)-41+1=1 by unfold origin;omega,
      ←run_add,←run_add] at h
  rw [scene,Bank.testAt,synchronized]
  change Has (run (layout a) (13*(15+129*second a))) 1 19 0x405f4
  rwa [show 13*(15+129*second a)=206+129*(13*second a-1)+118 by omega]

theorem activeOnset (e : ready a j) (m : model.marked (a.atStep j)) :
    Has (scene a j) 1 19 0x405f4 := by
  have p : a.hit := Classical.byContradiction (fun v => a.quiet v _ m)
  have z : j≤a.testAt := Nat.le_of_not_gt (fun g => e _ g (a.first p).2)
  have k : a.testAt≤j := Nat.le_of_not_gt (fun g => a.live _ g m)
  rw [Nat.le_antisymm z k]
  exact onset p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
