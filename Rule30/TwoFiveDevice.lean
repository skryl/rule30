import Rule30.TwoFiveLibrary
import Rule30.TwoFeedbackFiveWire

/-!
Compose arbitrary register replacements with individual raw queries,
using one common packet format. The time cost counts actual 13-tick
turns. No operation depends on a previous packet for its preparation.
-/
namespace Rule30.Two.Feedback.Five
open Control Recurrent

structure Device where
  tape : List Nat
  action : State → State
  safe : tape.all Dense.safe=true
  run : ∀ {x y : Row} {s : State}, Held x (Dense.load tape y) s →
    Held (frame x tape.length) y (action s)

namespace Device

def cost (d : Device) := d.tape.length
def Live (d : Device) (x y : Row) (s : State) := Held x (Dense.load d.tape y) s

def skip : Device where
  tape := []
  action := id
  safe := rfl
  run := by intro x y s h;rw [List.length_nil,frame_zero];exact h

def key (k : Maps.Key) : Device where
  tape := Maps.codes k
  action := Maps.applyKey k
  safe := Maps.safe k
  run := fun {_ _ _} h => Maps.Live.next (k:=k) (u:=[]) h

def ask (b : Bool) : Device where
  tape := commands b
  action := act b
  safe := Five.safe b
  run := fun {_ _ _} h => Held.next (b:=b) h

theorem tape_append (a b : List Nat) (y : Row) :
    Dense.load (a++b) y=Dense.load a (Dense.load b y) := by
  induction a with
  | nil => rfl
  | cons q a ih => rw [List.cons_append,Dense.load,Dense.load,ih]

def seq (d e : Device) : Device where
  tape := d.tape++e.tape
  action s := e.action (d.action s)
  safe := by rw [List.all_append,d.safe,e.safe];rfl
  run := by
    intro x y s h
    rw [tape_append] at h
    rw [List.length_append,frame_add]
    exact e.run (d.run h)

theorem cost_seq (d e : Device) : (d.seq e).cost=d.cost+e.cost := List.length_append
theorem apply_seq (d e : Device) (s : State) : (d.seq e).action s=e.action (d.action s) := rfl

def keys : Maps.Program → Device
  | [] => skip
  | k::u => (key k).seq (keys u)

theorem keys_law (u : Maps.Program) :
    (keys u).cost=2*u.length ∧ (keys u).action=Maps.eval u := by
  induction u with
  | nil => exact ⟨rfl,funext (fun _ => rfl)⟩
  | cons k u ih =>
    rw [keys,cost_seq,ih.1,List.length_cons,show (key k).cost=2 by rfl]
    refine ⟨by omega,funext (fun s => ?_)⟩
    rw [apply_seq,ih.2]
    rfl

def map (f : State → State) := keys (Maps.compile f)

theorem cost_map (f : State → State) : (map f).cost=10 := by
  rw [map,(keys_law _).1,Maps.width]

theorem apply_map (f : State → State) : (map f).action=f := by
  rw [map,(keys_law _).2,Maps.compiler]

def stream {α : Type} (f : α → State → State) : List α → Device
  | [] => skip
  | a::w => (map (f a)).seq (stream f w)

theorem trajectory {α : Type} (f : α → State → State) (w : List α) (s : State) :
    (stream f w).cost=10*w.length ∧
    (stream f w).action s=w.foldl (fun u a => f a u) s := by
  induction w generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    rw [stream,cost_seq,cost_map,(ih s).1,apply_seq,apply_map,(ih _).2,List.length_cons,
      List.foldl_cons]
    exact ⟨by omega,rfl⟩

variable {x y : Row} {s : State} {d e : Device}

theorem Live.split (h : (d.seq e).Live x y s) :
    d.Live x (Dense.load e.tape y) s ∧ e.Live (frame x d.cost) y (d.action s) := by
  change Held x (Dense.load (d.tape++e.tape) y) s at h
  rw [tape_append] at h
  exact ⟨h,d.run h⟩

theorem Live.front {b : Bool} (h : ((ask b).seq e).Live x y s) :
    x (-1)=b ∧ ((ask (!b)).seq e).Live (toggle x (-1)) y s := by
  have a : Five.Live x [b] (Dense.load e.tape y) s := h.split.1
  refine ⟨a.command,?_⟩
  change Held _ (Dense.load (Five.commands (!b)++e.tape) y) _
  rw [tape_append]
  exact a.reverse

end Device
end Rule30.Two.Feedback.Five
