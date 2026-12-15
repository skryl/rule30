import Rule30.TwoSixValveMuxSync

/-!
Four probe ports implement the comparator. Two have fixed
addresses, two are selected in order using the earlier samples
only. The routing equations have a unique solution.
-/
namespace Rule30.Two.Six.Valve.Mux.Panel
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

/-- Physical tap address, indexed by the four available ports. -/
def address (y : Channels) (r start : Tape) (i t : Nat) (p : Fin 4) :=
  if p.val<2 then p.val else pick y r start i t (p.val-2)

def wire (j : Nat) : Fin 4 :=
  if h : j<2 then ⟨j,by omega⟩ else ⟨side j+2,by have := two j;omega⟩

/-- Only these four bits can enter the line at tick t. -/
def samples (x y : Channels) (r start : Tape) (i t : Nat) : Fin 4 → Bool :=
  fun p => x t (address y r start i t p)

def Serves (x : Channels) (r start : Tape) (i : Nat) (y : Channels) :=
  ∀ t j, y t j=
    if address y r start i t (wire j)=j then samples x y r start i t (wire j) else false

variable {s : Board} {x y z : Channels} {r start : Tape} {i j t a b : Nat}

theorem causal (e : ∀ k d, d<i → Earlier k d t j → y k d=z k d) :
    address y r start i t (wire j)=address z r start i t (wire j) := by
  unfold address wire
  split
  · rfl
  simp only [Nat.not_lt.mpr (Nat.le_add_left 2 (side j)),if_false,Nat.add_sub_cancel]
  exact causal_pick e

theorem unique (f : Serves x r start i y) (g : Serves x r start i z) : y=z := by
  have equal (n t j : Nat) (l : 2*t+side j<n) : y t j=z t j := by
    induction n generalizing t j with
    | zero => omega
    | succ n ih =>
      have e : address y r start i t (wire j)=address z r start i t (wire j) := by
        apply causal
        intro k d _ u
        have := two d
        exact ih k d (by unfold Earlier at u;omega)
      rw [f t j,g t j,samples,samples,e]
  exact funext fun t => funext fun j => equal (2*t+side j+1) t j (by omega)

theorem chosen (h : Calibrated s) (g : Locked s r i a) (l : a≤b) (d : Nat) :
    pick (reduced (physical s b) r start i) r start i t d=
    pick (physical s b) r start i t d := by
  unfold pick
  congr 1
  funext j
  by_cases e : j<i
  · rw [wanted,wanted,same h g l (Nat.le_of_lt e)]
  simp only [wanted,decide_eq_false (show ¬(2≤j ∧ j<i ∧ side j=d) by omega),Bool.false_and]

theorem sparse_choice (h : Calibrated s) (g : Locked s r i a) (l : a≤b)
    (e : ∀ k j, j<i → x k j=physical s b k j) (d : Nat) :
    pick (reduced x r start i) r start i t d=pick x r start i t d := by
  have y (v u : Nat) : pick x r start i v u=pick (physical s b) r start i v u :=
    causal_pick (fun k j p _ => e k j p)
  rw [y,←chosen h g l]
  apply causal_pick
  intro k j p _
  rw [reduced,reduced,y]
  split
  · exact e k j p
  dsimp only
  split
  next f => rw [f,e k j p]
  rfl

theorem sparse (h : Calibrated s) (g : Locked s r i a) (l : a≤b)
    (e : ∀ k j, j<i → x k j=physical s b k j) (start : Tape) :
    Serves x r start i (reduced x r start i) := by
  intro t j
  rw [samples,address,wire]
  split
  next v => simp only [v,if_true,reduced]
  next v =>
    simp only [Nat.not_lt.mpr (Nat.le_add_left 2 (side j)),if_false,Nat.add_sub_cancel,
      sparse_choice h g l e]
    rw [reduced,if_neg v]

theorem serves (h : Calibrated s) (g : Locked s r i a) (l : a≤b) (start : Tape) :
    Serves (physical s b) r start i (reduced (physical s b) r start i) :=
  sparse h g l (fun _ _ _ => rfl) start

theorem output_eq (h : Calibrated s) (g : Locked s r i a) (l : a≤b)
    (f : Serves (physical s b) r start i y) :
    emit y r start i=routed (physical s b) r start i := by
  rw [unique f (serves h g l start)]
  rfl

end Rule30.Two.Six.Valve.Mux.Panel
