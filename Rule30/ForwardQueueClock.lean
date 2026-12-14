import Rule30.ForwardQueueRead
import Rule30.CompassQueueMarked

/-!
The observer stores an elapsed strobe count, a head address and an
end address. It receives a finite appendant table and the calibration
functions. Its update contains no source word and never reads more
than two stationary data samples per head. These integer registers
are unbounded.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (panel code install launch skip limit production cost)
open Pulse (Word)
open CTS (Program Config initial next)

structure Clock where
  elapsed : Nat
  head : Nat
  bound : Nat
  deriving DecidableEq, Repr

def start (k : Nat) : Clock := ⟨0,0,k⟩

def Clock.read (c : Clock) (r : Wiring) (y : Sensor) := r.peek y c.elapsed c.head

def Clock.move (c : Clock) (r : Wiring) (b : Bool) : Clock :=
  let (width,count) := if b then r.table c.head else (0,0)
  ⟨c.elapsed+(skip c.head b+2^c.bound*(2*count)),c.head+3,c.bound+3*width⟩

def Clock.next (c : Clock) (r : Wiring) (y : Sensor) :=
  match c.read r y with
  | none => c
  | some b => c.move r b

def Clock.report (c : Clock) (r : Wiring) (y : Sensor) : Option Nat → Bool
  | none => (c.read r y).isNone
  | some i => decide (c.head/3%r.size=i) && (c.read r y == some true)

def goal {p : Program} (mark : Option Nat) (v : Config p) : Prop :=
  match mark with
  | none => CTS.halted v
  | some i => v.phase.val=i ∧ v.tape.head?=some true

/-- Equality of stream indices pins the clock to an actual launch
on the original unedited row. No index is supplied to the observer. -/
structure Link {p : Program} (w : Word) (c : Clock) (v : Config p) : Prop where
  turn : v.phase=Queue.phase p c.head
  width : c.bound=limit c.head v.tape
  launchAt : launch 0 w+c.elapsed=launch c.head v.tape

variable {p : Program} {w : Word} {c : Clock} {v : Config p} {site : Int}

theorem begins (p : Program) (w : Word) :
    Link w (start (limit 0 w)) (initial p w) := by
  refine ⟨?_,rfl,rfl⟩
  apply Fin.ext
  simp [initial,start,Queue.phase]

theorem Link.row (h : Link w c v) :
    (panel p).after ((code p).row w) c.elapsed=install p c.head v.tape := by
  rw [encoded,Queue.Panel.clock,h.launchAt]
  rfl

theorem Link.read (h : Link w c v) (l : live p site) :
    c.read (wire p site) (capture p site w)=v.tape.head? := peek l h.launchAt

theorem Link.pop (h : Link w c v) (l : live p site) :
    let b := c.read (wire p site) (capture p site w)
    let x := (panel p).after ((code p).row w) c.elapsed
    (panel p).Pop x c.head b (skip c.head (b.getD false)) := physicalPop l h.launchAt

theorem Link.table (h : Link w c v) (site : Int) :
    let x := (panel p).after ((code p).row w) c.elapsed
    ((wire p site).table c.head).2=Queue.read p.size (Queue.data p).length x c.head := by
  dsimp only
  rw [h.row,(Queue.hardware ..).2]
  exact Queue.retrieved ..

theorem Link.detect (h : Link w c v) (l : live p site) (m : Option Nat) :
    c.report (wire p site) (capture p site w) m=true ↔ goal m v := by
  cases m with
  | none =>
    rw [Clock.report,h.read l,goal,CTS.halted]
    cases v.tape <;> simp
  | some i =>
    rw [Clock.report,h.read l,goal,h.turn]
    simp [Queue.phase,wire]

theorem moved (p : Program) (site : Int) (c : Clock) (b : Bool) (v : Word)
    (a : c.bound=limit c.head (b::v)) :
    c.move (wire p site) b=
      ⟨c.elapsed+cost p c.head b v,c.head+3,
        limit (c.head+3) (v++production p c.head b)⟩ := by
  rw [Queue.consLimit] at a
  have t : 2*Queue.signals (p.rules (Queue.phase p c.head))=
      Queue.body (p.rules (Queue.phase p c.head)) := Queue.twice _
  cases b <;>
    simp [Clock.move,wire,Queue.retrieved,cost,production,Queue.body,a,t,limit,
      Nat.mul_add,Nat.add_assoc]

theorem Link.advance (h : Link w c v) (l : live p site) :
    Link w (c.next (wire p site) (capture p site w)) (next v) := by
  rw [Clock.next,h.read l]
  rcases v with ⟨i,t⟩
  cases t with
  | nil => exact h
  | cons b t =>
    have a : i=Queue.phase p c.head := h.turn
    subst i
    have u := h.launchAt
    change launch 0 w+c.elapsed=launch c.head (b::t) at u
    have e : next (Config.mk (Queue.phase p c.head) (b::t))=
        ⟨Queue.phase p (c.head+3),t++production p c.head b⟩ := by
      have q := Queue.rotation p c.head
      cases b <;> simp [next,production] <;> exact Fin.ext q
    rw [e]
    change Link w (c.move _ b) _
    rw [moved p site c b t h.width]
    refine ⟨rfl,rfl,?_⟩
    dsimp only
    rw [←Nat.add_assoc,u,(Queue.crossed ..).2]

/-- When the word is nonempty the observed command duration is
exactly the one obtained by physical first returns in Queue. -/
theorem Link.duration (h : Link w c v) (l : live p site) (g : ¬CTS.halted v) :
    let r := wire p site
    let x := (panel p).after ((code p).row w) c.elapsed
    let d := (c.next r (capture p site w)).elapsed - c.elapsed
    0<d ∧ Queue.Event p.size (Queue.data p).length x false d := by
  dsimp only
  rw [h.row,Clock.next,h.read l]
  rcases v with ⟨i,t⟩
  cases t with
  | nil => exact False.elim (g rfl)
  | cons b t =>
    simp only [List.head?_cons,moved p site c b t h.width,Nat.add_sub_cancel_left]
    exact ⟨(Queue.crossed ..).1,(Queue.step ..).2 ⟨rfl,rfl⟩⟩

theorem Clock.growth (c : Clock) (r : Wiring) (y : Sensor) :
    (c.next r y).head≤c.head+3 := by
  rw [Clock.next]
  split
  · omega
  exact Nat.le_refl _

end Rule30.ForwardQueue
