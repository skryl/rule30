import Rule30.CyclicScanTempoRoute

/-! Physical singleton and pair commands on every preceding lap. If the
veto is clear, the first 00100 ends on the first empty command and the
first consecutive lows at the other detector end 41 ticks later. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Meter.Thirteen
set_option Elab.async false

def Released (y : Nat → Row) (j : Nat) :=
  FirstAt (fun i => hit (y i) 0) (13*j) ∧ (∀k<j,Lap y k) ∧ Drain y j ∧ Notified y j

def Quiet (y : Nat → Row) :=
  (∀ k, Lap y k) ∧ ∀ i, ¬hit (y i) 0 ∧ ¬Meter.Thirteen.alarm y i ∧ ¬Meter.alarm y i

variable {y : Nat → Row} {s n j k : Nat} {v a : Bool}

theorem waiting (h : ∀ i<13*k+13, Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0)
    (p : Lower (y (13*k+13)) 0 11) : Lap y k := by
  have u := (h (13*k) (by omega)).1.phase (u:=11) (by omega)
  refine ⟨singleton u,?_,paired (Meter.pairHigh ((h _ (by omega)).1.phase (by omega))),singleton p⟩
  exact Bool.eq_false_iff.mpr (fun r => (h (13*k) (by omega)).2 ⟨u.current,r⟩)

theorem Delivery.signal (h : Delivery y s n false a) :
    Released y (lap s n a) := by
  obtain ⟨u,z⟩ := h.pulse rfl
  have g := deliver u z n
  rw [show station n-41*↑n=0 by unfold station CyclicScan.Canal.base;omega] at g
  have r := h.idle g.1.2
  have m : Pulse (y (s+reach n a)) 0 := by rw [h.future];exact g.2
  have z (i : Nat) : y (s+reach n a+i)=run (y (s+reach n a)) i := by
    rw [Nat.add_assoc,h.future,h.future,run_add]
  change ∀ i<s+reach n a, _ at r
  rw [h.room.sync] at m r z
  refine ⟨⟨m.now,fun _ l => (r _ l).2⟩,?_,
    Meter.Thirteen.release (fun i l => ⟨(r i l).1 11,(r i l).1 26⟩) ⟨m.1,m.now.2⟩ z⟩
  intro k l
  apply waiting (fun _ u => r _ (by omega))
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt l) with b|b
  · exact (r _ (by omega)).1.phase (by omega)
  rw [show 13*k+13=13*lap s n a by omega]
  exact m.1

theorem Delivery.quiet (h : Delivery y s n true a) : Quiet y := by
  have z (i : Nat) : ¬hit (run (y s) i) 0 := by
    have g := h.lock rfl n i
    rwa [show station n-41*↑n=0 by unfold station CyclicScan.Canal.base;omega] at g
  have r (i : Nat) := h.idle (t:=i+1) (fun j _ => z j) i (by omega)
  exact ⟨fun _ => waiting (fun i _ => r i) ((r _).1.phase (by omega)),
    fun i => ⟨(r i).2,dormant (fun j _ => (r j).1 11),Meter.Thirteen.quiet (fun j _ => (r j).1 26)⟩⟩

theorem unique {P : Nat → Prop} {m t : Nat} (h : FirstAt P m) :
    FirstAt P t ↔ t=m := by
  constructor
  · intro r
    exact Nat.le_antisymm (Nat.le_of_not_gt fun k => r.2 m k h.1)
      (Nat.le_of_not_gt fun k => h.2 t k r.1)
  rintro rfl;exact h

theorem Delivery.verdict (h : Delivery y s n v a) :
    let first := s+reach n a
    ((∃ i,Meter.Thirteen.alarm y i) ↔ v=false) ∧
    (∀ i, FirstAt (Meter.Thirteen.alarm y) i ↔ v=false ∧ i=first+20) ∧
    (∀ i, FirstAt (Meter.alarm y) i ↔ v=false ∧ i=first+61) := by
  dsimp only
  cases v
  · obtain ⟨_,_,_,_,p,_,q⟩ := h.signal
    rw [h.room.sync]
    exact ⟨iff_of_true ⟨_,p.1⟩ rfl,fun i => (unique p).trans (and_iff_right rfl).symm,
      fun i => (unique q).trans (and_iff_right rfl).symm⟩
  have r := h.quiet.2
  exact ⟨iff_of_false (fun ⟨i,z⟩ => (r i).2.1 z) (by decide),
    fun i => iff_of_false (fun z => (r i).2.1 z.1) (fun z => Bool.false_ne_true z.1.symm),
    fun i => iff_of_false (fun z => (r i).2.2 z.1) (fun z => Bool.false_ne_true z.1.symm)⟩

theorem Route.signal (h : Route y s n false a) : Released y (lap s n a) :=
  h.delivery.signal

theorem Route.quiet (h : Route y s n true a) : Quiet y :=
  h.delivery.quiet

theorem Route.verdict (h : Route y s n v a) :
    let first := s+reach n a
    ((∃ i,Meter.Thirteen.alarm y i) ↔ v=false) ∧
    (∀ i, FirstAt (Meter.Thirteen.alarm y) i ↔ v=false ∧ i=first+20) ∧
    (∀ i, FirstAt (Meter.alarm y) i ↔ v=false ∧ i=first+61) :=
  h.delivery.verdict

end Rule30.CyclicScan.Tempo
