import Rule30.CompassBellApertureSevenSoundPortPilotCode
import Rule30.WatchHeadCanalReturn

/-! No restriction on the age or location of a proposed return.
A low at the selected delimiter rules them all out. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open Watched.Control.Seven.Edge

def PacketSeen (x : Row) := ∃t n,Return.Ready (run x t) n

variable {x : Row} {t n : Nat}

theorem excluded (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=false) : ¬PacketSeen x := by
  have q : ¬Watched.alarm.eventually x := by
    rintro ⟨u,f⟩
    by_cases a : u≤t
    · exact Latch.before p.1 _ a f
    rw [show u=t+(u-t) by omega,run_add] at f
    exact absent (lock p h) ⟨_,f⟩
  rintro ⟨u,m,g⟩
  have r : Sound.Quiet x u := fun i _ e => q ⟨i,e⟩
  exact q ⟨_,(atZero _).mpr (Return.passage (armed p) r g).1.1⟩

theorem sent (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n)) :
    Return.Ready (run x (t+55)) (Latch.distance t (13*n)) := by
  have a := (launch p h z 0).2
  rw [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at a
  rw [run_add]
  exact ⟨fun i _ => a.1 i,a.2⟩

theorem timing (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n))
    {u m : Nat} (l : u≤arrival t n) (g : Return.Ready (run x u) m) :
    u+129*m=arrival t n := by
  have a := first p h z
  have r : Sound.Quiet x u := fun i b => a.2 i (by omega)
  have e := (Return.passage (armed p) r g).1
  rcases Nat.lt_trichotomy (u+129*m) (arrival t n) with b|b|b
  · exact False.elim (a.2 _ b ((atZero _).mpr e.1))
  · exact b
  exact False.elim (e.2 _ b ((atZero _).mp a.1))

theorem sustain (l : Lower x 0 t) (q : ¬Watched.alarm.eventually x) (k : Nat) :
    Lower (run x k) 0 (t+k) := by
  induction k with
  | zero => exact l
  | succ k ih => exact ih.next (fun e => q ⟨k,(atZero _).mpr e⟩)

theorem disabled (p : Plate (run x t) (station t n)) (k : Nat) :
    Sound.face (run (trial (run x t) (station t n+31) false) k)=Sound.beat (t+k) := by
  have a : Sound.Quiet x t := fun i l => Latch.before p.1 _ (by omega)
  apply Sound.normal (sustain _ (veto p) k)
  intro i
  rw [trial,if_neg (by unfold station Latch.origin site;omega),(a.lower (armed p))]

namespace Slot
variable (s : Slot) {w v : Word}

theorem detected (a : Queue.launch 0 w+s.u=Queue.launch s.j v) :
    PacketSeen (s.row w) ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true ⟨_,_,sent (s.ready w) (s.tip a) (s.cleared a)⟩ rfl
  | cons b v => exact iff_of_false (excluded (s.ready w) (s.tip a)) (by simp)

theorem notice (a : Queue.launch 0 w+s.u=Queue.launch s.j []) :
    Return.Ready (run (s.row w) (s.time+55)) (Latch.distance s.time (13*s.n)) ∧
    Sound.Break (s.row w) (arrival s.time s.n+1) ∧
    ∀k,Sound.face (run (trial (run (s.row w) s.time) (s.base+31) false) k)=
      Sound.beat (s.time+k) :=
  ⟨sent (s.ready w) (s.tip a) (s.cleared a),s.report a,disabled (s.ready w)⟩

end Slot
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
