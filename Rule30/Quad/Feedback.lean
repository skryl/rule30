import Rule30.Quad.Seed

/-!
Observe an intermediate port on every visit to a stationary circuit.
Changing its two adjacent physical sites in a diagnostic copy leaves
the remaining branches, the flight back to the sampling point and
the next autonomous visit intact.
-/
namespace Rule30.Quad.Station
open Preload (Bits)
open ReturnMemory (Out departing)
open FiniteDriver (Machine)

def last (p : Processor) (f : Q → Bool) :=
  (Loop.build [output f]).run (Adapter.exit (departing (wire p) p.length))

def pre (u : List Stage) (x : Row) :=
  Loop.answer u (Adapter.sample (Probe.event x 0))

variable {x : Row} {b : Bool} {u v : List Stage} {s : Stage} {f : Q → Bool}

theorem before (h : Ready x (circuit (u++v) f) b) :
    let p := circuit (u++v) f
    Loop.Live (run x (45+Loop.total u)) (-23+Loop.drift u)
      (pre u x) ((Loop.build v).run (last p f)) := by
  let p := circuit (u++v) f
  have h0 := h.enter
  have eq : p.driver.run (departing (wire p) p.length) =
      (Loop.build u).run ((Loop.build v).run (last p f)) := by
    change ((Loop.build (u++v)).comp ((Loop.build [output f]).comp
      (Adapter.driver Adapter.reflector 13 6))).run _ = _
    rw [Machine.combine,Machine.combine,Adapter.feed_run,Loop.concat]
    rfl
  rw [eq] at h0
  dsimp only
  rw [run_add]
  exact Loop.pass u h0

def time (u : List Stage) (s : Stage) := 45+Loop.total u+s.delay
def point (u : List Stage) (s : Stage) : Int := -23+Loop.drift u+s.atPort

theorem port (h : Ready x (circuit (u++s::v) f) b) (n : Nat) :
    let p := circuit (u++s::v) f
    Port (run x (time u s)) (point u s) n ((Loop.build v).run (last p f))
      s.key (s.value (pre u x)) := by
  have r := before h
  dsimp only at r ⊢
  rw [Loop.build_run] at r
  rw [time,run_add]
  exact r.port n

def change (x : Row) (u : List Stage) (s : Stage) (t : Q) :=
  edit (run x (time u s)) (point u s) s.key t

def remaining (v : List Stage) (f : Q → Bool) :=
  72+Loop.total v+(output f).duration+6

def signal (x : Row) (u : List Stage) (s : Stage) (v : List Stage)
    (f : Q → Bool) (t : Q) :=
  f (Loop.answer v (mix t (s.value (pre u x))))

theorem sums (u v : List Stage) :
    Loop.total (u++v)=Loop.total u+Loop.total v ∧
    Loop.drift (u++v)=Loop.drift u+Loop.drift v := by
  induction u with
  | nil => simp [Loop.total,Loop.drift]
  | cons s u ih =>
    rw [List.cons_append,Loop.total,Loop.total,Loop.drift,Loop.drift,ih.1,ih.2,
      Nat.add_assoc,Int.add_assoc]
    exact ⟨rfl,rfl⟩

theorem duration_eq (u v : List Stage) (s : Stage) (f : Q → Bool) :
    let p := circuit (u++s::v) f
    time u s + (remaining v f+10*p.length) = duration p := by
  dsimp only [duration,circuit,time,remaining]
  rw [(sums _ _).1,Loop.total,show s.duration=s.delay+72 by rfl]
  omega

theorem launch (h : Ready x (circuit (u++s::v) f) b) (t : Q) :
    let p := circuit (u++s::v) f
    let y := run (change x u s t) (remaining v f)
    Motion.Left y (-↑p.length) (departing (wire p) p.length) ∧
    Out y (-↑p.length) (signal x u s v f t) := by
  let p := circuit (u++s::v) f
  have z := before h
  dsimp only at z
  rw [Loop.build_run] at z
  have h0 := Loop.pass v (z.change t)
  rw [last,Loop.build_run] at h0
  have h1 := h0.next
  rw [output_ok] at h1
  have h2 := Adapter.output h1
  have shift : -23 + Loop.drift u + s.shift + Loop.drift v + (output f).shift - 8 =
      -↑p.length := by
    change _ = -((31-Loop.drift (u++s::v)-(output f).shift).toNat : Int)
    have a := drift (u++s::v)
    have c := direction (output f)
    have d := (sums u (s::v)).2
    rw [Loop.drift] at d
    omega
  rw [←run_add,←run_add,←run_add,←run_add,shift] at h2
  rw [show 72+(Loop.total v+((output f).duration+6))=remaining v f by unfold remaining;omega] at h2
  exact h2

theorem delivered (h : Ready x (circuit (u++s::v) f) b) (t : Q) :
    let p := circuit (u++s::v) f
    let y := change x u s t
    let value := signal x u s v f t
    Ready (run y (remaining v f+10*p.length)) p value ∧
    ∀ i : Nat, i<p.length → run y (remaining v f+(10*i+2)) (-↑p.length+i+1)=value := by
  let p := circuit (u++s::v) f
  obtain ⟨a,d⟩ := launch h t
  have z := d.advance a (head p)
  rw [←run_add,show -↑p.length+↑p.length=(0:Int) by omega] at z
  refine ⟨⟨z.1,z.2⟩,?_⟩
  intro i hi
  change i<p.length at hi
  rw [show p.length=p.length-i+i by omega,ReturnMemory.departing_add] at a
  rw [show p.length-i+i=p.length by omega] at a
  have m := d.advance a (ReturnMemory.departing_head (head _) _)
  rw [show p.length-i=p.length-i-1+1 by omega,departing] at m
  rw [run_add,run_add]
  exact m.2.value m.1

end Rule30.Quad.Station
