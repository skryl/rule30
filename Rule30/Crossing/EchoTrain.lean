import Rule30.Crossing.EchoCapture

/-!
A list of protected instructions with varying widths and durations.
An explicit trace supplies the verified width available after each
instruction. The remaining half-line is tracked independently.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live.Train
open Packet Plan.Packed Routing Strip

def load : List Op → Row → Row
  | [], y => y
  | p::ps,y => p.load (load ps y)

def run (x : Row) : List Op → Row
  | [] => x
  | p::ps => run (p.turn x) ps

def present (x : Row) : List Op → Prop
  | [] => True
  | p::ps => p.Present x ∧ present (p.turn x) ps

def ticks : List Op → Nat
  | [] => 0
  | p::ps => p.ticks + ticks ps

def width : List Op → Nat
  | [] => 0
  | p::ps => p.width + width ps

def safe : List Op → Prop
  | [] => True
  | p::ps => Protected p ∧ safe ps

def protects : List Op → List (List Bool) → Bool
  | [], [] => true
  | p::ps,b::bs => elapsed b == p.ticks && check 0 0 p.width p.bits b && protects ps bs
  | _,_ => false

theorem geometry (x : Row) (ps : List Op) :
    run x ps = atSite (front x (ticks ps)) (-(width ps:Int)) := by
  induction ps generalizing x with
  | nil => funext i;simp [run,ticks,width,front,atSite,Rule30.run]
  | cons p ps ih =>
    rw [run,ih,Connect.turn_eq,Connect.local_eq,←combine,ticks,width]
    funext i
    rw [atSite,atSite,atSite]
    congr 1;omega

variable {x y : Row} {ps : List Op}

theorem certify {bs : List (List Bool)} (h : protects ps bs = true) : safe ps := by
  induction ps generalizing bs with
  | nil => trivial
  | cons p ps ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [protects,Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨Strip.protects h.1.1 h.1.2,ih h.2⟩

theorem supplied (h : safe ps) (a : Same x (load ps y) 0) :
    present x ps ∧ Same (run x ps) y 0 := by
  induction ps generalizing x with
  | nil => exact ⟨trivial,a⟩
  | cons p ps ih =>
    rw [safe] at h
    obtain ⟨u,v⟩ := Banks.loaded h.1 (load ps y)
    have m := Op.Present.other u a
    have k := ih (x:=p.turn x) h.2 (fun j hj => (h.1 m a j hj).trans (v j hj))
    exact ⟨⟨m,k.1⟩,k.2⟩

structure Trace where
  n : Nat
  word : Nat
  steps : List Bool

def valid (w z : Nat) (n a : Nat) : List Op → List Trace → Bool
  | [], [] => decide (w ≤ n) && agree w a z
  | p::ps, q::qs =>
    elapsed q.steps == p.ticks &&
    check q.n q.word (p.width+n) (join 1 p.width p.bits a) q.steps &&
    valid w z q.n q.word ps qs
  | _, _ => false

theorem sound {n a w z : Nat} {qs : List Trace} (h : present x ps)
    (d : Has x 0 n a) (e : valid w z n a ps qs = true) : Has (run x ps) 0 w z := by
  induction ps generalizing x n a qs with
  | nil =>
    cases qs with
    | nil =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
      exact d.replace e.1 e.2
    | cons => contradiction
  | cons p ps ih =>
    rw [present] at h
    cases qs with
    | nil => contradiction
    | cons q qs =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at e
      have r : Has (p.turn x) 0 q.n q.word := by
        rw [Connect.turn_eq];exact moved h.1 d e.1.1 e.1.2
      exact ih h.2 r e.2

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live.Train
