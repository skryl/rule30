import Rule30.PentaTollEastStrikeGridFifoOrderPath

/-! A list of slots with optional symbols. The saved flag is computed
by the physical packet. In particular later optional slots can show
a bit that was absent from the western instructions at startup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

structure Op where
  face : Face
  mode : Mode

abbrev Script := List Op
abbrev Command := Option (Mode × Port)

def Op.put (a : Op) (q : Bool) := update a.mode q (a.face.value q)

def finishFlag (q : Bool) : Script → Bool
  | [] => q
  | a::r => finishFlag (a.put q) r

def symbols (q : Bool) : Script → Word
  | [] => []
  | a::r =>
    let u := symbols (a.put q) r
    if a.face.valid q then a.face.value q :: u else u

def load : Command → Row → Row
  | none => Reference.load
  | some (m,c) => pass m c

def plan : Script → Nat → Command
  | [],_ => none
  | a::r,0 => some (a.mode,r.head?.map Op.face)
  | _::r,k+1 => plan r k

def state (q : Bool) : Script → Nat → Quint.Label
  | [],k => Closed.packet (Append.post q k)
  | a::_,0 => Stem.packet (a.face.value q) q
  | a::r,k+1 => state (a.put q) r k

def report (q : Bool) (r : Script) (k : Nat) := decide (r.length≤k ∧ finishFlag q r=false)

theorem loadPins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  rcases c with _|⟨m,p⟩
  · exact Reference.loadPins h
  exact passPins m p h

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩

def job (r : Script) : Spool.Job Command where
  c := controller
  plan := plan r
  state := state false r
  report := report false r
  size := Spool.limit r.length

variable {x y : Row} {q : Bool} {r : Script} {k : Nat}

theorem first (r : Script) (q : Bool) : state q r 0=following (r.head?.map Op.face) q := by
  cases r <;> rfl

theorem shifted (a : Op) (r : Script) (q : Bool) (k : Nat) :
    report q (a::r) (k+1)=report (a.put q) r k := by
  simp [report,finishFlag]

theorem cycle (r : Script) (q : Bool) (k : Nat) (h : Held x (load (plan r k) y) (state q r k)) :
    Stem.Cycle x y (state q r (k+1)) (report q r k) ∧
      (report q r k=true → Plate.Ready (run x 69537)) := by
  induction r generalizing q k with
  | nil =>
    rw [state,plan,load] at h
    have e : report q [] k=Drain.empty (Append.post q k) := by
      apply Bool.eq_iff_iff.mpr
      rw [report,decide_eq_true_eq,finishFlag,Append.post,Reference.state]
      simp
    rw [e,state]
    exact ⟨Stem.terminal _ h,fun _ => Plate.regular h⟩
  | cons a r ih =>
    cases k with
    | zero =>
      rw [state,plan,load] at h
      rw [show report q (a::r) 0=false by simp [report],state,first]
      exact ⟨deliver _ _ _ _ h,by simp⟩
    | succ k =>
      rw [plan,state] at h
      rw [state,shifted]
      exact ih (a.put q) k h

theorem valid (r : Script) : (job r).Valid := fun k _ {_ _} h => cycle r false k h

theorem bound (r : Script) : r.length<(job r).size ∧ (job r).size≤r.length+7 :=
  ⟨(Spool.enough _).1,(Spool.enough _).2.1⟩

theorem exactTimes (r : Script) (t : Nat) :
    Plate.alarm.fires (run (job r).row t) ↔
      finishFlag false r=false ∧ ∃k,r.length≤k ∧ k<(job r).size ∧ t=524288*k+69537 := by
  rw [(valid r).exact]
  change (∃k,k<(job r).size ∧ t=524288*k+69537 ∧ report false r k=true) ↔ _
  simp only [report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,a,b,c,d⟩
    exact ⟨d,k,c,a,b⟩
  rintro ⟨d,k,c,a,b⟩
  exact ⟨k,a,b,c,d⟩

theorem pin (c : Command) (y : Row) : load c y (-1)=false := by
  rcases c with _|⟨m,p⟩
  · rfl
  cases m <;> rfl

theorem low (h : k<(job r).size) : (job r).slot k (-1)=false := by
  have a := ((valid r).runs (Nat.le_of_lt h)).base (-1) (by decide)
  rw [Spool.Job.stock,show (job r).size-k=(job r).size-(k+1)+1 by omega,Spool.roll] at a
  exact a.trans (pin _ _)

theorem front {a : Op} {s : Script} (h : k<(job r).size)
    (g : state false r k=state q (a::s) 0) :
    (job r).slot k 7=a.face.value q ∧ (job r).slot k 2=q := by
  have t : Held ((job r).slot k) ((job r).stock k) (state false r k) :=
    (valid r).runs (Nat.le_of_lt h)
  rw [g,state] at t
  exact ⟨(Stem.sample t 7 (by decide)).trans (Stem.observe _ _).1,
    (Stem.sample t 2 (by decide)).trans (Stem.observe _ _).2⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
