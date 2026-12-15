import Rule30.DoubleTapeRemoteCode

/-! Every finite list of command rewrites admits the same receiver
with no bound on the blank gaps or on payload duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler
set_option Elab.async false


open Pent (Mode Down)
open Pent.Rewrite (active Pass)
open Pent.Rewrite.Report (result)
open Pent.Rewrite.Report renaming duration → ticks
open Two.Feedback.Five

def path : List Pass → Row
  | [] => Velocity.arm
  | p::ps => p.make (path ps)

def seed (ps : List Pass) (q : Pent.State) : Row := fun j =>
  if j< -2 then path ps (j+2) else Pent.select (Pent.seed 4) q j

def start (ps : List Pass) (q : Pent.State) := shift (seed ps q) (-2)

def Ready (ps : List Pass) (x : Row) (q : Pent.State) := Down x (path ps) ∧ Mode x q

variable {ps us : List Pass} {x : Row} {q : Pent.State} {p : Pass}

theorem loaded (ps : List Pass) (q : Pent.State) : Ready ps (seed ps q) q := by
  refine ⟨?_,((Pent.seed_ready 4).select q).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem Ready.issue (h : Ready (p::ps) x q) :
    p.Trace (run x p.date) (path ps) (p.digit ^^ active q) :=
  Pass.natural (p:=p) h.1 (Pent.Rewrite.signal h.2)

theorem Ready.next (h : Ready (p::ps) x q) :
    Ready ps (run x p.period) (p.next (active q)) :=
  Pass.send (p:=p) h.1 (Pent.Rewrite.signal h.2)

theorem Ready.advance (h : Ready (us++ps) x q) :
    Ready ps (run x (ticks us)) (result us q) := by
  induction us generalizing x q with
  | nil => exact h
  | cons p us ih =>
    rw [ticks,run_add]
    exact ih h.next

theorem Ready.done (h : Ready ps x q) :
    Terminal (shift x (-2)) (ticks ps) (active (result ps q)) := by
  have v : Ready [] (run x (ticks ps)) (result ps q) :=
    Ready.advance (us:=ps) (by rw [List.append_nil];exact h)
  constructor
  · rw [translated]
    exact v.1
  · rw [translated]
    exact (Pent.Rewrite.signal v.2).1
  rw [translated]
  exact (Pent.Rewrite.signal v.2).2

theorem terminal (ps : List Pass) (q : Pent.State) :
    Terminal (start ps q) (ticks ps) (active (result ps q)) :=
  (loaded ps q).done

def delay (ps : List Pass) := date (ticks ps) (index (ticks ps))
def input (ps : List Pass) (q : Pent.State) := shift (start ps q) (site (index (ticks ps)))

theorem first (ps : List Pass) (q : Pent.State) (t : Nat) :
    First (input ps q) t ↔ t=delay ps ∧ result ps q=0 := by
  rw [input,(terminal ps q).first (Nat.le_refl _)]
  simp [active,delay]

theorem detect (ps : List Pass) (q : Pent.State) :
    alarm.eventually (input ps q) ↔ result ps q=0 := by
  rw [input,(terminal ps q).eventually (Nat.le_refl _)]
  simp [active]

def encoder (p : List Bool → List Pass) (q : List Bool → Pent.State) :=
  encode 46 (fun w => start (p w) (q w)) (fun w => ticks (p w))

theorem encoded (p : List Bool → List Pass) (q : List Bool → Pent.State) (w : List Bool) :
    (encoder p q).row w=input (p w) (q w) := by
  apply physical w (terminal (p w) (q w))
  intro j hi
  rw [start,shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem output (p : List Bool → List Pass) (q : List Bool → Pent.State) (w : List Bool) (t : Nat) :
    First ((encoder p q).row w) t ↔ t=delay (p w) ∧ result (p w) (q w)=0 := by
  rw [encoded,first]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
