import Rule30.CompassBellApertureSevenSoundPortPilotRoute
import Rule30.DrainCompiled

/-! For each finite number of complete generations, a single prepared
inspection. Actual exhaustion gives a fixed-site loss. No qualifying
packet can return at any time on a rejecting installation. The
quantifier over generation counts is outside the Rule 30 orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open CTS (Program halted)
open Flare.Focus
open Watched.Control.Seven.Edge

variable (p : Program) (n : Nat) (w : Word)

theorem after {d i : Nat} (a : i≤d) (h : halted (Path.state p w i)) :
    halted (endAt p d w) := by
  rcases bulk p w d with l|l
  · have e : index p d w=i := by
      apply Nat.le_antisymm _ (Nat.le_trans a l)
      exact Nat.le_of_not_lt (fun b => live p d w i b h)
    rwa [endAt,e]
  exact l

theorem settled {d : Nat} (h : halted (endAt p d w)) (m : Nat) :
    plan p w (d+m)=plan p w d := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,plan,ih]
    exact stable (p:=p) (w:=w) (d:=d) h

theorem same {d : Nat} (h : Sound.Failed (board p d n w)) (m : Nat) :
    board p (d+m) n w=board p d n w := by
  rw [installed,installed,slot,slot,index,index,age,age,settled p w ((empty p d n w).mp h) m]

theorem controlled {d : Nat} (bound : Halts CTS.next halted (CTS.initial p w) →
    ∃i≤d,halted (Path.state p w i)) :
    Sound.Failed (board p d n w) ↔ Halts CTS.next halted (CTS.initial p w) := by
  rw [empty]
  refine ⟨fun h => ⟨_,h⟩,fun h => ?_⟩
  obtain ⟨i,l,g⟩ := bound h
  exact after p w l g

theorem success (h : Halts CTS.next halted (CTS.initial p w)) :
    ∃d,∀m,board p (d+m) n w=board p d n w ∧
      Sound.Break (board p (d+m) n w) (loss p d n w) := by
  obtain ⟨d,h⟩ := h
  have a := after p w (Nat.le_refl d) h
  refine ⟨d,fun m => ?_⟩
  have e := same p n w ((empty p d n w).mpr a) m
  rw [e]
  exact ⟨rfl,(yes p d n w a).2.1⟩

theorem forever (h : ¬Halts CTS.next halted (CTS.initial p w)) (d : Nat) :
    Sound.Rings (board p d n w) ∧ ¬PacketSeen (board p d n w) :=
  no p d n w (fun u => h ⟨_,u⟩)

theorem search :
    Halts CTS.next halted (CTS.initial p w) ↔ ∃d, Sound.Failed (board p d n w) := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,(empty p d n w).mpr (after p w (Nat.le_refl d) h)⟩
  rintro ⟨d,h⟩
  exact ⟨_,(empty p d n w).mp h⟩

theorem marked (q : Plan.Target) :
    Halts CTS.next q.marked (CTS.initial q.prog w) ↔
      ∃d, Sound.Failed (board (Drain.compile q) d n (Drain.seed q w)) := by
  rw [Drain.exhaustion]
  exact search _ _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
