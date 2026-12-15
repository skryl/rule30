import Rule30.WatchHeadSentryCycle

/-! Two continuously armed four-cell patterns. The late pattern is the literal Siren flag. Every tick within the round is accounted for. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def alarm (quick : Bool) : Detector := ⟨25,[quick,true,true,quick],by decide +revert⟩

def delay (quick : Bool) : Nat := if quick then 14 else 19

theorem bits (q : Bool) (x : Row) :
    (alarm q).fires x ↔ x 25=q ∧ x 26=true ∧ x 27=true ∧ x 28=q := by
  constructor
  · intro h
    exact ⟨h ⟨0,by change 0<4; decide⟩,h ⟨1,by change 1<4; decide⟩,h ⟨2,by change 2<4; decide⟩,h ⟨3,by change 3<4; decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,hi⟩
  change i<4 at hi
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

theorem observation (q : Bool) (v : Watched.Control.Rail) (x : Nat) :
    (alarm q).fires (build v x) ↔ (if q then early x else signal x)=true := by
  rw [bits,show (25:Int)=1+↑(24:Nat) by decide,show (26:Int)=1+↑(25:Nat) by decide,
    show (27:Int)=1+↑(26:Nat) by decide,show (28:Int)=1+↑(27:Nat) by decide,
    Watched.Control.right,Watched.Control.right,Watched.Control.right,Watched.Control.right]
  cases q <;> simp [early,signal,and_assoc]

theorem detects {y : Nat} (a : valid y) (q : Bool) (t : Nat) (h : t<20) :
    (alarm q).fires (run (installed y) t) ↔ active y=true ∧ t=delay q := by
  obtain ⟨z,b⟩ := stage a t h
  have e := close h z
  rw [b,observation]
  cases q <;> simp [delay,e.2.1,e.2.2.1]

def First (q : Bool) (x : Row) (n : Nat) :=
  (alarm q).fires (run x n) ∧ ∀ t<n, ¬(alarm q).fires (run x t)

theorem due (q : Bool) : delay q<20 := by cases q <;> decide

theorem accepted {y : Nat} (h : valid y) (g : active y=true) (q : Bool) :
    First q (installed y) (delay q) := by
  exact ⟨(detects h q _ (due q)).mpr ⟨g,rfl⟩,fun t b f =>
    (Nat.ne_of_lt b) ((detects h q t (Nat.lt_trans b (due q))).mp f).2⟩

theorem missed {y : Nat} (h : valid y) (g : active y=false) (q : Bool) :
    ∀ t<20, ¬(alarm q).fires (run (installed y) t) := by
  intro t b f
  exact Bool.false_ne_true (g.symm.trans ((detects h q t b).mp f).1)

theorem literal : (alarm false).pattern=Siren.flag := rfl

def stop (y : Nat) := active y=true

def sim (q : Bool) : Simulation advance stop (alarm q) where
  Rel y x := valid y ∧ x=installed y
  finish := by
    rintro y _ ⟨h,rfl⟩ g
    exact ⟨_,(accepted h g q).1⟩
  advance := by
    rintro y _ ⟨h,rfl⟩ g
    have a : active y=false := Bool.eq_false_iff.mpr g
    have p := restored h a
    exact ⟨20,by decide,⟨p.1,p.2⟩,missed h a q⟩

theorem exactAlarm {y : Nat} (h : valid y) (q : Bool) :
    (alarm q).eventually (installed y) ↔ Halts advance stop y :=
  ((sim q).correct (show (sim q).Rel y (installed y) from ⟨h,rfl⟩)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
