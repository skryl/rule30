import Rule30.WatchHeadCanalTwinNorDialTape

/-! Trip already supplies a synchronized delivery over any distance.
The same orbit also supports the four-sample detector at site −3,
watched continuously from the start of the entire computation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Rule30.CyclicScan
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

variable {y : Nat → Row} {s n : Nat} {v a : Bool}

theorem answers (h : Tempo.Delivery y s n v a) :
    Answers y (!v) (s+Tempo.reach n a) := by
  cases v
  · obtain ⟨q,z⟩ := h.pulse rfl
    have g := deliver q z n
    rw [show Tempo.station n-41*↑n=0 by unfold Tempo.station CyclicScan.Canal.base;omega] at g
    have r := h.idle g.1.2
    have m : Pulse (y (s+Tempo.reach n a)) 0 := by rw [h.future];exact g.2
    have w := h.room.sync a
    let j := Tempo.lap s n a-1
    have u : Cycle.date j+5=s+Tempo.reach n a := by
      have e : 0<Tempo.reach n a := by cases a <;> simp [Tempo.reach,Tempo.delay] <;> omega
      unfold Cycle.date j;omega
    have f : Fire (y (Cycle.date j+5)) := by rw [u];exact ⟨m.1,m.now.2⟩
    have b : ∀i<Cycle.date j+5,y i (-3)=Meter.Thirteen.beat 3 i :=
      fun _ l => (r _ (by rwa [u] at l)).1 3
    have e (i : Nat) : y (Cycle.date j+5+i)=run (y (Cycle.date j+5)) i := by
      rw [u,Nat.add_assoc,h.future,h.future,run_add]
    have c := (Cycle.fromZero b f e).2.2.2
    rw [show Cycle.date j+13=s+Tempo.reach n a+8 by omega] at c
    exact ⟨iff_of_true ⟨_,c.2.2.2.1⟩ rfl,fun _ => ⟨m,⟨m.now,fun _ l => (r _ l).2⟩,c⟩,
      fun l => by contradiction⟩
  have z (i : Nat) : ¬hit (run (y s) i) 0 := by
    have g := h.lock rfl n i
    rwa [show Tempo.station n-41*↑n=0 by unfold Tempo.station CyclicScan.Canal.base;omega] at g
  have l (i : Nat) := h.idle (t:=i+1) (fun j _ => z j) i (by omega)
  have r (i : Nat) : y i (-3)=Meter.Thirteen.beat 3 i := (l i).1 3
  exact ⟨iff_of_false (fun ⟨_,k⟩ => Cycle.dormant (fun j _ => r j) k) Bool.false_ne_true,
    fun g => False.elim (Bool.false_ne_true g),
    fun _ i => ⟨r i,(l i).2,Cycle.dormant (fun j _ => r j)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
