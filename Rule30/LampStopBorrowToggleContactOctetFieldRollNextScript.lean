import Rule30.LampStopBorrowToggleContactOctetFieldRollNextWire

/-!
An arithmetic event can be followed by a second stationary
computer with a fixed local observer throughout. If the first
test fires, only the first hit is asserted. If it does not, every
hit for all time is exactly a high READ on the second computer.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

open Rule30.LampStop.Borrow

def rings (z : Row) := ∃t,alarm (Rule30.run z t)
def call (c : Bool) (k n : Nat) := date c k+81+(288*n+96)
def stage (c : Bool) (k : Nat) (w : List Write.Op) (s x y : Bool) :=
  route c k (Write.Finite.install w s) x y
def stream (c : Bool) (k : Nat) (g : Write.Script) (s x y : Bool) :=
  route c k (Write.load (Write.compile g) s) x y

theorem selectedFirst (c : Bool) (k : Nat) (v : Row) (x y : Bool) (h : pick c x y=false) :
    alarm (Rule30.run (route c k v x y) (date c k)) ∧
    ∀t,t<date c k → ¬alarm (Rule30.run (route c k v x y) t) :=
  ⟨(turn c x y k v).mpr h,fun _ l=>quiet _ _ _ _ _ l⟩

private theorem casesOf (c : Bool) (k : Nat) (v : Row) (x y : Bool) :
    rings (route c k v x y) ↔ pick c x y=false ∨ rings (route c k v c c) := by
  by_cases h : pick c x y=false
  · exact iff_of_true ⟨_,(selectedFirst c k v x y h).1⟩ (Or.inl h)
  have e : x=c ∧ y=c := by unfold pick at h;simpa using h
  rw [or_iff_right h,e.1,e.2]

private theorem addCancel (a b c : Nat) : (a+b=a+c) ↔ b=c := by omega

theorem finite (c : Bool) (k : Nat) (w : List Write.Op) (s : Bool) (t : Nat) :
    let z := stage c k w s c c
    alarm (Rule30.run z t) ↔ ∃n,∃l:n<w.length,t=call c k n ∧ w[n]=.read ∧
      Rule30.run z (date c k+81+288*n) 61=true := by
  dsimp only [stage]
  by_cases l : t<date c k+81
  · apply iff_of_false (gap c k (s:=s) (face_sites _ _) l)
    rintro ⟨n,a,p,_⟩
    unfold call at p
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,finiteAlarm (transferred c k _)]
  apply exists_congr
  intro n
  apply exists_congr
  intro a
  rw [call,addCancel,←run_add]

theorem state (c : Bool) (k : Nat) (w : List Write.Op) (s : Bool) (n : Nat) (l : n≤w.length) :
    Rule30.run (stage c k w s c c) (date c k+81+288*n) 61=Write.state (Write.Finite.script w) s n := by
  have h := Write.Finite.raw (transferred c k (Write.Finite.install w s)) n l
  rw [shiftedRun,shift,←run_add] at h
  exact h

theorem detects (c : Bool) (k : Nat) (w : List Write.Op) (s x y : Bool) :
    rings (stage c k w s x y) ↔ pick c x y=false ∨
      ∃n,∃l:n<w.length,w[n]=.read ∧ Write.state (Write.Finite.script w) s n=true := by
  rw [stage,casesOf]
  apply or_congr_right
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,l,_,a,b⟩ := (finite c k w s t).mp p
    exact ⟨n,l,a,by rwa [←state c k w s n (Nat.le_of_lt l)]⟩
  rintro ⟨n,l,a,b⟩
  exact ⟨_,(finite c k w s _).mpr ⟨n,l,rfl,a,by rwa [state c k w s n (Nat.le_of_lt l)]⟩⟩

theorem endless (c : Bool) (k : Nat) (g : Write.Script) (s : Bool) (t : Nat) :
    alarm (Rule30.run (stream c k g s c c) t) ↔
      ∃n,t=call c k n ∧ g n=.read ∧ Write.state g s n=true := by
  unfold stream
  by_cases l : t<date c k+81
  · apply iff_of_false (gap c k (s:=s) (face_sites _ _) l)
    rintro ⟨n,p,_⟩
    unfold call at p
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,streamAlarm (transferred c k _)]
  simp only [call,addCancel]

theorem unlimited (c : Bool) (k : Nat) (g : Write.Script) (s x y : Bool) :
    rings (stream c k g s x y) ↔ pick c x y=false ∨
      ∃n,g n=.read ∧ Write.state g s n=true := by
  rw [stream,casesOf]
  apply or_congr_right
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,a,b⟩ := (endless c k g s t).mp p
    exact ⟨n,a,b⟩
  rintro ⟨n,a,b⟩
  exact ⟨_,(endless c k g s _).mpr ⟨n,rfl,a,b⟩⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
