import Rule30.Quad.Suffix

/-!
A natural-number recurrence for the entire evolving right side, even
when the sample at a specified visit is replaced. The ordinary
recurrence contains no edits or external input.
-/
namespace Rule30.Quad.Compact
open Packet Plan.Packed
open Motion (Left)
open Station (Ready wire seed)
open ReturnMemory (Out departing)

def sampleWord (a : Nat) := drive a Probe.pattern 35
def fromSample (a : Nat) :=
  let q := evolve (join 1 34 Adapter.sensor a) 10
  back (evolve (join 1 14 body q) 17) 21

def cycle (a : Nat) := fromSample (sampleWord a)

def history (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => cycle (history a k)

def plan := departing (wire processor) 21

def AtRead (x : Row) := Left x 0 (Adapter.entry (driver.run plan))

variable {x : Row} {a : Nat} {b : Bool}

theorem exposure (h : Ready x processor b) (s : Suffix x 1 a) :
    AtRead (run x 35) ∧ Suffix (run x 35) 1 (sampleWord a) := by
  have p := h.left
  rw [←Station.fixed] at p
  have k := Probe.ready p h.data
  exact ⟨k.1,Suffix.script (j:=0) s k.2⟩

theorem AtRead.finish (h : AtRead x) (s : Suffix x 1 a) :
    Ready (run x 237) processor (!(x 1)) ∧ Suffix (run x 237) 1 (fromSample a) := by
  have i := Adapter.input (j:=1) h
  have m := processor.execute (v:=plan) (b:=x 1) i
  change Left (run (run x 10) 17) (-21) plan ∧
    Out (run (run x 10) 17) (-21) (!(x 1)) at m
  have left : ∀ k, Preload.Before x 1 k (Adapter.entry (driver.run plan)) :=
    fun _ i _ => h i
  have g : Has x (-33) 34 Adapter.sensor :=
    (Adapter.written (a:=Adapter.sensor) (n:=34) left).1
  have start := Suffix.prepend (j:=(-33)) (n:=34) s g
  have k := start.after 10
  have d : driver.run plan = Adapter.write body 14
      (Preload.rewind (wordOf false) 17 plan) := by
    funext n
    rw [driver,FiniteDriver.Machine.combine,BranchLoop.rewind_run,
      FiniteDriver.Machine.delay_ok,Adapter.write]
  rw [d] at i
  have f : Has (run x 10) (-37) 14 body :=
    (Adapter.written (a:=body) (n:=14) i.strip).1
  have y := Suffix.prepend (j:=(-37)) (n:=14) k f
  have w := (y.after 17).back (j:=(-21)) (v:=wire processor) (n:=21) m.2 m.1
    (Station.head processor)
  have z := m.2.advance (y:=wire processor) (k:=21) m.1 (Station.head processor)
  rw [←run_add,←run_add] at w z
  exact ⟨⟨z.1,z.2⟩,w⟩

theorem step (h : Ready x processor b) (s : Suffix x 1 a) :
    Ready (run x 272) processor (!(run x 35 1)) ∧ Suffix (run x 272) 1 (cycle a) := by
  obtain ⟨r,y⟩ := exposure h s
  have z := r.finish y
  rwa [←run_add] at z

theorem epochs (h : Ready x processor b) (s : Suffix x 1 a) (k : Nat) :
    Suffix (run x (k*272)) 1 (history a k) := by
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [Nat.succ_mul,run_add]
    exact (step (h.forever k) ih).2

theorem initial (b : Bool) (u : Nat) :
    Suffix (seed processor b u) 1 (Station.payload b u) := by
  intro i
  rw [seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]

end Rule30.Quad.Compact
