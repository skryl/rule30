import Rule30.LampStopStationFeedback
import Rule30.QuickStopFreeLookQueue
import Rule30.QuickStopFreeSpanBoard

/-!
The physical gate operates on three previously verified families of
tag inputs. The moving parsers appear only in the correspondence
theorems. Recognition uses the same five fixed sites at every tick.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Rotor.Front.Pair.Compass.Queue.Binary (Report)
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway (Tape)
set_option Elab.async false

variable {x : Row} {k : Nat}

def joint (x : Row) (k : Nat) := eligible x k ∧ A x k=true ∧ C x k=true

theorem event (h : Primed x) (l : 3≤k) :
    joint x k ↔ Port.Queue.alarm.fires (run x (due k)) := by
  constructor
  · rintro ⟨e,a,c⟩
    exact (((physical h e l).2.1 a c).2.2.1 _).mpr rfl
  intro b
  have v : reports x (due k) := by
    rw [Port.Queue.alarm,h.armed.spot] at b
    exact h.armed.exact_word.mpr b
  obtain ⟨i,m,f⟩ := (h.exact.2.2.2 _).mp v
  have time := Lead.timing h m
  have eq : i=k := by unfold due at f;omega
  subst i
  have q := (ordinary h m.2 l).2.2.1
  rw [m.1,eq_comm,Bool.and_eq_true] at q
  exact ⟨m.2,q⟩

theorem terminal (h : Primed x) (l : 3≤k) (p : joint x (k+1)) : Loop x k := by
  refine loop h ⟨?_,p.1⟩ l
  rw [(ordinary h p.1 (by omega)).2.2.1,p.2.1,p.2.2]
  rfl

theorem short (s : Tape) (l : 3≤k) :
    joint (Port.Queue.start s) k ↔
      (∃ i,(Port.Queue.clock s).RawReport [1,0,0] 1 i 0) ∧ k=Port.Queue.count s := by
  rw [event (Port.Queue.ready s) l,Port.Queue.exact,←(Port.Queue.firstReport s).2.2]
  unfold due Port.Queue.date
  exact and_congr_right fun _ => by omega

theorem pairs (s : Pairs.Tape) (l : 3≤k) :
    joint (Pairs.start s) k ↔
      (∃ i,Report (Pairs.clock s) [0,2] 0 i 0) ∧ k=Pairs.count s := by
  rw [event (Pairs.ready s) l,Pairs.exact,←(Pairs.firstReport s).2.2]
  unfold due Pairs.date
  exact and_congr_right fun _ => by omega

theorem shelf (s : Shelf.Tape) (l : 3≤k) :
    joint (Shelf.start s) k ↔
      (∃ i,Report (Shelf.outerClock s) [0,2] 0 i 0) ∧ k=Shelf.count s := by
  rw [event (Shelf.ready s) l,Shelf.exact,(Shelf.firstReport s).2.2.1,Shelf.live]
  unfold due Shelf.date
  exact and_congr_right fun _ => by omega

theorem generated :
    Loop (Port.Queue.start Port.Queue.child) 55 ∧
    Loop (Pairs.start Pairs.early) 116 ∧ Loop (Pairs.start Pairs.later) 97 :=
  ⟨loop (Port.Queue.ready _) (Port.Queue.positive Port.Queue.child rfl).1 (by decide),
    loop (Pairs.ready _) (Pairs.positive Pairs.early rfl).1 (by decide),
    loop (Pairs.ready _) (Pairs.positive Pairs.later rfl).1 (by decide)⟩

/-- One ordinary input with over a thousand successive gate tests. -/
theorem thousand :
    Loop Span.master 1005 ∧
    ∀ i, 3≤i → i<1006 →
      G Span.master i=true ∧ Map.Ten.Break (force Span.master i false) (due i) := by
  have h := Span.last.1
  have e := Span.last.2.1
  refine ⟨loop h e (by decide),?_⟩
  intro i l m
  have b : eligible Span.master i := fun j hj => e.2 j (by omega)
  refine ⟨?_,(control h b l).1⟩
  rw [decision h b l,e.2 _ m]
  rfl

end Rule30.LampStop.Station
