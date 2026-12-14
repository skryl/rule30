import Rule30.Quad.Probe
import Rule30.Quad.Branch

/-!
A stationary right-end interface for a list of four-way branches.
At every visit the current 36-cell word is sampled by a raw Rule 30
cell. The resulting register crosses the entire program, including
the two-site ports, then a positive-speed carrier returns to the
sampling location. The whole right side evolves throughout.
-/
namespace Rule30.Quad.Station
open Preload (Bits)
open Motion (Left)
open ReturnMemory (Out departing)
open FiniteDriver (Machine)
open Probe (expose event)

structure Processor where
  driver : Machine
  send : Bool → Bool
  ticks : Nat
  length : Nat
  execute : ∀ {x : Row} {v : Bits} {b : Bool},
    Loop.Live x (-23) (Adapter.sample b) (driver.run v) →
    Left (run x ticks) (-↑length) v ∧ Out (run x ticks) (-↑length) (send b)

def device (p : Processor) :=
  (MotionDriver.emit expose).comp
    ((Adapter.driver Adapter.sensor 34 10).comp
      (p.driver.comp (MotionDriver.leave p.length)))

def wire (p : Processor) := (device p).source

theorem fixed (p : Processor) :
    Motion.code (Adapter.entry (p.driver.run (departing (wire p) p.length))) expose = wire p := by
  have h : (device p).delayed := fun _ _ => rfl
  have w : (device p).run (wire p) = wire p := (device p).fixed h
  rw [device,Machine.combine,MotionDriver.emit_ok,Machine.combine,Adapter.feed_run,
    Machine.combine,MotionDriver.leave_ok] at w
  exact w

theorem head (p : Processor) : wire p 0=true := by rw [←fixed];rfl

structure Ready (x : Row) (p : Processor) (b : Bool) : Prop where
  left : Left x 0 (wire p)
  data : Out x 0 b

def duration (p : Processor) := 45 + p.ticks + 10*p.length

variable {x : Row} {p : Processor} {b : Bool}

theorem Ready.read (h : Ready x p b) : run x 35 1 = event x 0 := by
  have m := h.left
  rw [←fixed] at m
  have z := Probe.read m h.data
  rwa [Int.zero_add] at z

theorem Ready.enter (h : Ready x p b) :
    Loop.Live (run x 45) (-23) (Adapter.sample (event x 0))
      (p.driver.run (departing (wire p) p.length)) := by
  have a := Probe.ready (v:=Adapter.entry (p.driver.run (departing (wire p) p.length)))
    (x:=x) (by rw [fixed];exact h.left) h.data
  have i := Adapter.input (j:=1) a.1
  rw [←run_add,h.read] at i
  exact i

theorem Ready.depart (h : Ready x p b) :
    Left (run x (45+p.ticks)) (-↑p.length) (departing (wire p) p.length) ∧
    Out (run x (45+p.ticks)) (-↑p.length) (p.send (event x 0)) := by
  rw [run_add]
  exact p.execute h.enter

theorem Ready.flight (h : Ready x p b) (i : Nat) (hi : i<p.length) :
    run x (45+p.ticks+(10*i+2)) (-↑p.length+i+1) = p.send (event x 0) := by
  obtain ⟨s,r⟩ := h.depart
  rw [show p.length=p.length-i+i by omega,ReturnMemory.departing_add] at s
  rw [show p.length-i+i=p.length by omega] at s
  have m := r.advance s (ReturnMemory.departing_head (head _) _)
  rw [show p.length-i=p.length-i-1+1 by omega,departing] at m
  rw [run_add,run_add]
  exact m.2.value m.1

theorem Ready.next (h : Ready x p b) :
    Ready (run x (duration p)) p (p.send (event x 0)) := by
  have z := h.depart.2.advance h.depart.1 (head p)
  rw [←run_add,show -↑p.length+↑p.length=(0:Int) by omega] at z
  exact ⟨z.1,z.2⟩

def response (x : Row) (p : Processor) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => p.send (event (run x (k*duration p)) 0)

theorem Ready.forever (h : Ready x p b) (k : Nat) :
    Ready (run x (k*duration p)) p (response x p b k) := by
  induction k with
  | zero => simpa [run,response]
  | succ k ih =>
    rw [Nat.succ_mul,run_add,response]
    exact ih.next

/-- Attach any four-state branch list to the stationary interface.
A final stage converts its chosen one-bit observation to an outbound
carrier. -/
private theorem budget (u : List Op) (q : Q) : 12*beats q u ≤ cells u := by
  induction u generalizing q with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have e : 12*units g q ≤ width g := by
      cases g <;> simp only [units,width] <;> (try split) <;> decide
    have a := ih (act g q)
    rw [beats,cells_cons]
    omega

theorem direction (s : Stage) : s.shift ≤ -129 := by
  have m : launch s.turns ≤ beats 0 s.ops + 3 := by
    have h := s.timing 0
    cases e : s.route 0 with
    | none =>
      rw [e,Hits] at h
      omega
    | some a =>
      rw [e,Hits] at h
      have lo : 31 ≤ slot a := by unfold slot;split <;> decide
      unfold launch nominal
      omega
  have k := budget s.ops 0
  unfold Stage.shift Stage.atPort Stage.delay Stage.room box
  omega

theorem drift (u : List Stage) : Loop.drift u ≤ 0 := by
  induction u with
  | nil => exact Int.le_refl _
  | cons s ss ih =>
    rw [Loop.drift]
    have := direction s
    omega

def output (f : Q → Bool) :=
  Test.make [] (fun q => Adapter.outgoingState (f q)) (fun _ => Int.le_refl _)

theorem output_ok (f : Q → Bool) (q : Q) :
    (output f).result q = Adapter.outgoingState (f q) := by
  rw [output,Test.answer,if_pos (show count q [] = 0 from rfl)]

def circuit (u : List Stage) (f : Q → Bool) : Processor where
  driver := (Loop.build u).comp
    ((Loop.build [output f]).comp (Adapter.driver Adapter.reflector 13 6))
  send := fun a => f (Loop.answer u (Adapter.sample a))
  ticks := Loop.total u + (output f).duration + 6
  length := (31 - Loop.drift u - (output f).shift).toNat
  execute := by
    intro x v b h
    rw [Machine.combine,Machine.combine,Adapter.feed_run,Loop.build_run] at h
    have initial := Loop.pass u h
    have endState := initial.next
    rw [output_ok] at endState
    have z := Adapter.output endState
    have d := drift u
    have e := direction (output f)
    rw [←run_add,←run_add,show -23 + Loop.drift u + (output f).shift - 8 =
        -↑(31-Loop.drift u-(output f).shift).toNat by omega] at z
    exact z

end Rule30.Quad.Station
