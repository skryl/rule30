import Rule30.TwoReachRaceTaps
import Rule30.TwoFiveStation
import Rule30.TwoFeedbackParityInput

/-!
Send a race result to any subsequent five-state device in the
same autonomous run. In particular, a final map tests any desired
subset of controller states. The stationary detector then has a
single possible date, independent of both programs and operands.
-/
namespace Rule30.Two.Reach.Race.Station
open Feedback.Five (State eval Device detector)
open Feedback
open Recurrent (frame translate)

def load : List Bool → Device
  | [] => Device.skip
  | b::w => (Device.ask b).seq (load w)

theorem loaded (w : List Bool) :
    (load w).cost=3*w.length ∧ ∀ s : State, (load w).action s=eval w s := by
  induction w with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons b w ih =>
    rw [load,Device.cost_seq,ih.1,show (Device.ask b).cost=3 by rfl,List.length_cons]
    refine ⟨by omega,fun s => ?_⟩
    rw [Device.apply_seq,ih.2]
    rfl

def size (u : Device) := u.turns+u.delay

def encode (u : Device) (s : State) :=
  Feedback.patch Parity.period (fun _ => -66*(size u:Int)) (fun _ => 72*size u+8)
    (fun _ => u.board s)

theorem built (u : Device) (s : State) : (encode u s).row []=u.board s := by
  apply Feedback.patched
  · intro i h
    change i< -66*(size u:Int) at h
    let j := (-66*(size u:Int)-i-1).toNat
    have a : Parity.period.read j=decide (j%2=0) := by
      have v : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact v ⟨_,Nat.mod_lt j Parity.period.positive⟩
    have v := Device.exterior u u.delay
    change Pad.Fixed (u.strip u.delay) (size u) at v
    change Parity.period.read j=u.seed u.delay s (i-6*(size u:Int))
    rw [a,Device.seed,if_pos (by omega),v _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  intro i h
  change -66*(size u:Int)+↑(72*size u+8:Nat)≤i at h
  change u.seed u.delay s (i-6*(size u:Int))=false
  rw [Device.seed,if_neg (by omega),if_neg (by omega)]

variable {d e : Shape} (x : Job d) (y : Job e) (p : Plan)

def source (h : Nat) := load ((code d e p h).map (value x y))

theorem action (h : Nat) (s : State) : (source x y p h).action s=trace x y p s h :=
  ((loaded _).2 s).trans (compiled _ _ _ _ _)

theorem cost (h : Nat) : (source x y p h).cost=3*count d e p h := by
  rw [source,(loaded _).1,List.length_map]
  rfl

def rounds (d e : Shape) (p : Plan) (h extra : Nat) :=
  2049*(3*count d e p h+extra+106)

theorem size_seq (h : Nat) (u : Device) :
    size ((source x y p h).seq u)=rounds d e p h u.cost := by
  unfold size Device.delay Device.turns rounds
  rw [Device.cost_seq,cost]
  omega

/-- Hand off the entire physical packet to an arbitrary preloaded
continuation. No information about the result enters the next tape. -/
theorem pass (h : Nat) (s : State) (u : Device) (t : Nat) :
    detector.fires (run (((source x y p h).seq u).board s) t) ↔
      t=13*rounds d e p h u.cost+4 ∧ u.action (trace x y p s h)=0 := by
  rw [Device.pulse,Device.apply_seq,action,Device.date,← size,size_seq]

def select (g : State → Bool) := Device.map (fun s => if g s then 0 else 1)
def circuit (h : Nat) (g : State → Bool) := (source x y p h).seq (select g)
def install (h : Nat) (s : State) (g : State → Bool) := encode (circuit x y p h g) s
def date (d e : Shape) (p : Plan) (h : Nat) := 13*rounds d e p h 10+4

theorem geometry (h : Nat) (s : State) (g : State → Bool) :
    (install x y p h s g).start []= -66*↑(rounds d e p h 10) ∧
    ((install x y p h s g).data []).length=72*rounds d e p h 10+8 := by
  simp only [install,encode,Feedback.patch,List.length_ofFn,circuit,select,size_seq,
    Device.cost_map,and_self]

theorem pulse (h : Nat) (s : State) (g : State → Bool) (t : Nat) :
    detector.fires (run ((install x y p h s g).row []) t) ↔
      t=date d e p h ∧ g (trace x y p s h)=true := by
  rw [install,built,circuit,pass,select,Device.cost_map,Device.apply_map,date]
  cases g (trace x y p s h) <;> simp

end Rule30.Two.Reach.Race.Station
