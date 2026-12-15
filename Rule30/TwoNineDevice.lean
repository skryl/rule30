import Rule30.TwoNine

/-!
Compose the four physical keys. Costs count 13-tick turns.
The lower command tape depends only on the devices chosen.
-/
namespace Rule30.Two.Feedback.Nine
open Control Recurrent
set_option Elab.async false

abbrev Word := List Key

def cost : Word → Nat
  | [] => 0
  | k::w => k.codes.length+cost w

def eval : Word → State → State
  | [],s => s
  | k::w,s => eval w (k.act s)

theorem cost_append (u v : Word) : cost (u++v)=cost u+cost v := by
  induction u with
  | nil => simp [cost]
  | cons k u ih => rw [List.cons_append,cost,cost,ih,Nat.add_assoc]

theorem eval_append (u v : Word) (s : State) : eval (u++v) s=eval v (eval u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => rw [List.cons_append,eval,eval,ih]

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

def key (k : Key) : Device where
  tape := k.codes
  action := k.act
  safe := k.safe
  run := fun {_ _ _} h => Key.execute (k:=k) h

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

def keys : Word → Device
  | [] => skip
  | k::u => (key k).seq (keys u)

theorem keys_law (u : Word) :
    (keys u).cost=Nine.cost u ∧ (keys u).action=eval u := by
  induction u with
  | nil => exact ⟨rfl,funext (fun _ => rfl)⟩
  | cons k u ih =>
    rw [keys,cost_seq,ih.1,Nine.cost]
    refine ⟨rfl,funext (fun s => ?_)⟩
    rw [apply_seq,ih.2]
    rfl

variable {x y : Row} {s : State} {d e : Device}

theorem Live.split (h : (d.seq e).Live x y s) :
    d.Live x (Dense.load e.tape y) s ∧ e.Live (frame x d.cost) y (d.action s) := by
  change Held x (Dense.load (d.tape++e.tape) y) s at h
  rw [tape_append] at h
  exact ⟨h,d.run h⟩

end Device
end Rule30.Two.Feedback.Nine
