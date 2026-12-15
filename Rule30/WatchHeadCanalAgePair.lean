import Rule30.WatchHeadCanalAgeMark

/-! Achieving common command times. Fix the prefix and the length
of the suffix, independently of the bit under inspection. Every
earlier physical Queue boundary occurs at the same tick. The
installation uses the one-time inverse strip of Latch.Slot. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Pair
open Compass.Pulse (Word)
open CTS (Program)
open Latch (Slot)

def stamp (p : Program) (w : Word) (length i : Nat) :=
  Latch.Scan.span p 0 (3*(w.length+1+length)) (w.take i)

def unit (p : Program) (n : Nat) (w : Word) (length : Nat) : Slot :=
  ⟨Queue.data p,3*w.length,stamp p w length w.length,n⟩

def code (p : Program) (n : Nat) (w : Word) (length : Nat) :=
  Latch.encode (fun _ => unit p n w length)

variable (p : Program) (n : Nat) (w v : Word) (b : Bool)

theorem placement :
    (code p n w v.length).row (w++b::v)=(unit p n w v.length).row (w++b::v) :=
  Latch.placed _ _

theorem table :
    ((unit p n w v.length).clock (w++b::v)).Enabled p :=
  (unit p n w v.length).enabled p rfl _

theorem earlier (i : Nat) (h : i≤w.length) :
    let c := (unit p n w v.length).clock (w++b::v)
    Latch.Scan.Path p c 0 i (stamp p w v.length i) := by
  intro c
  have g : c.E+0=launch 0 (w.take i++(w.drop i++b::v)) := by
    rw [←List.append_assoc,List.take_append_drop,Nat.add_zero]
    rfl
  have f := Latch.Scan.path (table p n w v b) g
  rw [←List.append_assoc,List.take_append_drop,limit,List.length_append,List.length_cons,
    List.length_take,Nat.min_eq_left h,Nat.zero_add,Nat.zero_add,
    show w.length+(v.length+1)=w.length+1+v.length by omega] at f
  exact f

theorem path :
    let s := unit p n w v.length
    Run p (s.clock (w++b::v)) 0 w.length s.u :=
  convert (table p n w v b) (earlier p n w v b w.length (Nat.le_refl _))

theorem timed :
    let s := unit p n w v.length
    launch 0 (w++b::v)+s.u=launch s.j (b::(v++Latch.Scan.emitted p 0 w)) := by
  have h := Latch.Scan.runLength p 0 w (b::v)
  rw [limit,limit,List.length_append,List.length_cons,Nat.zero_add,Nat.zero_add,
    show w.length+(v.length+1)=w.length+1+v.length by omega] at h
  dsimp only [unit,stamp]
  rw [List.take_length]
  exact h

theorem live (h : 2≤w.length) :
    let s := unit p n w v.length
    let c := s.clock (w++b::v)
    c.row s.u (c.tap (s.j+1))=b ∧
    run c.x s.time (s.base+31)=b ∧
    (Watched.alarm.eventually c.x ↔ b=true) ∧
    (b=true → Watched.Control.First c.x (s.time+(55+129*Latch.distance s.time n))) ∧
    (∀ u, Watched.alarm.eventually (trial (run c.x s.time) (s.base+31) u) ↔ u=true) := by
  intro s c
  have e := timed p n w v b
  have a := s.sender e
  exact ⟨a.1,a.2,s.reading e (by unfold s unit;dsimp;omega)⟩

theorem qualified (q : Plan.Target) (g : phase q.prog (3*w.length)=q.mark) (h : 2≤w.length) :
    let s := unit q.prog n w v.length
    let c := s.clock (w++b::v)
    Watched.alarm.eventually c.x ↔ c.Mark q.prog.size q.mark.val (c.row s.u) := by
  intro s c
  exact s.marked (p:=q) _ _ b g (timed q.prog n w v b) (by unfold s unit;dsimp;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Pair
