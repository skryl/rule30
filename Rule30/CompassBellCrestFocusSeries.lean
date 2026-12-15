import Rule30.CompassBellCrestFocusCycle
import Rule30.CompassBellCrestGridSeriesInputs

/-!
On Series tapes a single fixed site gives the answer from the
start of each command. The same answer is recoverable at all
thirteen ordinary ticks, using at most two of five fixed sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized)

variable {a : Bank} {j t : Nat}

theorem enters (a : Bank) : Blind.Start (layout a) 0 ∧ Blind.Guard (layout a) 0 0 := by
  apply Blind.guard
  intro i l
  rw [layout,ridge,if_neg]
  rintro (e|e)
  · change i=origin (first a)+55 at e
    unfold origin at e;omega
  obtain ⟨k,_,v⟩ := List.mem_map.mp e
  change origin k+61=i at v
  unfold origin at v;omega

theorem guardAt (e : ready a j) :
    Blind.Start (scene a j) 0 ∧ Blind.Guard (scene a j) 0 0 := by
  have q : Blind.Quiet (layout a) 0 (13*j) :=
    fun i l u => prior e _ (by omega) ((Canal.atZero _).mpr u)
  obtain ⟨h,g⟩ := enters a
  exact ⟨h.reset q,g.reset h q⟩

theorem packet (p : a.hit) : Pulse (sample a a.testAt) 0 := by
  have r := (order a).mpr p
  have h := front (m:=first a) (active a).1 (active a).2
  have g := earliest .gt (first a) (second a)
  have v := depart r
  rw [show min (first a) (second a)=second a by omega] at h g
  have d : Pulse (run (layout a) 206) (origin (second a)) := by
    apply v.copy
    intro i l
    rw [←g.after 206 i (by omega)]
    exact h.after 206 _ (by omega)
  have q := (d.arrival (13*second a)).2
  rw [←run_add,show origin (second a)-41*↑(13*second a:Nat)=0 by unfold origin;omega] at q
  rw [sample,scene,←run_add,Bank.testAt,synchronized,show
    13*(15+129*Bell.Crest.Scan.Split.Grid.Series.port a.h a.index)+11=
      206+129*(13*second a) by unfold second;omega]
  exact q

theorem pulseAt (e : ready a j) (u : hit (run (scene a j) 11) 0) :
    Pulse (run (scene a j) 11) 0 := by
  have m := (immediate e).mp ((Canal.atZero _).mpr u)
  have p : a.hit := Classical.byContradiction (fun v => a.quiet v _ m)
  have z : j≤a.testAt := Nat.le_of_not_gt (fun g => e _ g (a.first p).2)
  have k : a.testAt≤j := Nat.le_of_not_gt (fun g => a.live _ g m)
  rw [Nat.le_antisymm z k]
  exact packet p

theorem boundary (e : ready a j) : scene a j 4=false ↔ model.marked (a.atStep j) := by
  obtain ⟨h,g⟩ := guardAt e
  have w := immediate e
  rw [Canal.atZero,sample,g.immediate h (pulseAt e),Blind.branch,Bool.not_eq_true'] at w
  exact w

theorem traceAt (e : ready a j) (r : t<13) :
    Blind.observe (run (scene a j) t) 0 t=(!scene a j 4) := by
  obtain ⟨h,g⟩ := guardAt e
  exact g.cycle h (pulseAt e) r

theorem carriesAll (e : ready a j) (q : (a.atStep j).phase=model.mark) (r : t<13) :
    (a.atStep j).tape.head?=some (Blind.observe (run (scene a j) t) 0 t) := by
  rw [traceAt e r,←traceAt e (t:=10) (by decide)]
  exact carries e q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series

theorem headEveryTick {s : CTS.Config model.prog} {x : Row} (e : sim.Rel s x)
    (q : s.phase=model.mark) (t : Nat) (r : t<13) :
    s.tape.head?=some (Blind.observe (run x t) 0 t) := by
  rcases e with ⟨a,j,p,rfl,rfl⟩
  exact carriesAll p q r

theorem headNow {s : CTS.Config model.prog} {x : Row} (e : sim.Rel s x)
    (q : s.phase=model.mark) : s.tape.head?=some (!x 4) :=
  headEveryTick e q 0 (by decide)

theorem markedNow {s : CTS.Config model.prog} {x : Row} (e : sim.Rel s x) :
    x 4=false ↔ model.marked s := by
  rcases e with ⟨a,j,p,rfl,rfl⟩
  exact boundary p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
