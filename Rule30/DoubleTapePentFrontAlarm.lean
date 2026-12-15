import Rule30.DoubleTapePentFrontGeometry
import Rule30.DoubleTapeRemoteCode
import Rule30.DoubleTapePentRewriteStream

/-!
Finite lists of westbound trains, each ending at the same station.
The final receiver is independent of every distance and train length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Alarm
open Two.Feedback
set_option Elab.async false

abbrev Script := List Program
def path : Script → Row
  | [] => Five.Velocity.arm
  | ps::ws => make ps (path ws)

def duration : Script → Nat
  | [] => 0
  | ps::ws => period ps+duration ws

def state : Script → State → State
  | [],q => q
  | ps::ws,q => state ws (next ps q)

def seed (ws : Script) (q : State) : Row := fun j =>
  if j< -2 then path ws (j+2) else Pent.select (Pent.seed 4) q j

def Ready (ws : Script) (x : Row) (q : State) := Down x (path ws) ∧ Mode x q
def start (ws : Script) (q : State) := shift (seed ws q) (-2)
def turns (ws : Script) := Remote.index (duration ws)
def delay (ws : Script) := Remote.date (duration ws) (turns ws)
def input (ws : Script) (q : State) := shift (start ws q) (Remote.site (turns ws))
def encoder (w : List Bool → Script) (q : List Bool → State) :=
  Remote.encode 46 (fun b => start (w b) (q b)) (fun b => duration (w b))

variable {ws vs : Script} {ps us : Program} {p : Cell} {x : Row} {q : State}

theorem loaded (ws : Script) (q : State) : Ready ws (seed ws q) q := by
  refine ⟨?_,((Pent.seed_ready 4).select q).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem Ready.step (h : Ready (ps::ws) x q) :
    Ready ws (run x (period ps)) (next ps q) := send (ps:=ps) h.1 h.2

theorem Ready.advance (h : Ready (vs++ws) x q) :
    Ready ws (run x (duration vs)) (state vs q) := by
  induction vs generalizing x q with
  | nil => exact h
  | cons ps vs ih =>
    rw [duration,run_add,state]
    exact ih h.step

theorem Ready.done (h : Ready ws x q) :
    Remote.Terminal (shift x (-2)) (duration ws) (Rewrite.active (state ws q)) := by
  have e : Ready [] (run x (duration ws)) (state ws q) :=
    Ready.advance (vs:=ws) (by simpa using h)
  constructor
  · rw [Remote.translated];exact e.1
  · rw [Remote.translated];exact (Rewrite.signal e.2).1
  rw [Remote.translated];exact (Rewrite.signal e.2).2

theorem terminal (ws : Script) (q : State) :
    Remote.Terminal (start ws q) (duration ws) (Rewrite.active (state ws q)) :=
  (loaded ws q).done

theorem first (ws : Script) (q : State) (t : Nat) :
    Remote.First (input ws q) t ↔ t=delay ws ∧ state ws q=0 := by
  rw [input,turns,(terminal ws q).first (Nat.le_refl _)]
  simp [Rewrite.active,delay,turns]

theorem detect (ws : Script) (q : State) :
    Remote.alarm.eventually (input ws q) ↔ state ws q=0 := by
  rw [input,turns,(terminal ws q).eventually (Nat.le_refl _)]
  simp [Rewrite.active]

theorem encoded (w : List Bool → Script) (q : List Bool → State) (b : List Bool) :
    (encoder w q).row b=input (w b) (q b) := by
  apply Remote.physical b (terminal (w b) (q b))
  intro j hi
  rw [start,shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem output (w : List Bool → Script) (q : List Bool → State) (b : List Bool) (t : Nat) :
    Remote.First ((encoder w q).row b) t ↔ t=delay (w b) ∧ state (w b) (q b)=0 := by
  rw [encoded,first]

def compile (fs : List (State → State)) : Script := fs.map Geometry.compile

theorem time (fs : List (State → State)) : duration (compile fs)=41126*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change duration (Geometry.compile f::compile fs)=_
    rw [duration,Geometry.time,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem result (fs : List (State → State)) (q : State) :
    state (compile fs) q=fs.foldl (fun s f => f s) q := by
  induction fs generalizing q with
  | nil => rfl
  | cons f fs ih =>
    change state (Geometry.compile f::compile fs) q=_
    rw [state,Geometry.action,ih,List.foldl_cons]

theorem table (fs : List (State → State)) (q : State) (t : Nat) :
    let T := 41126*fs.length
    Remote.First (input (compile fs) q) t ↔
      t=Remote.date T (Remote.index T) ∧ fs.foldl (fun s f => f s) q=0 := by
  rw [first,result,delay,turns,time]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Alarm
