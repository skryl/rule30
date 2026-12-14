import Rule30.PacketTables
import Rule30.Simulation

/-!
A finite list of commands followed by a periodic tail can run unattended.
The three-state machine implements each letter of any three-state automaton
with at most five commands. Every prefix is read on the same Rule 30 orbit.
Identity letters take zero commands, so consecutive checkpoints may coincide.
-/
namespace Rule30.Packet

namespace Machine
variable {C S : Type} (p : Machine C S)

/-- Commands are listed in execution order, starting closest to the register. -/
def execute (s : S) (u : List C) := u.foldl (fun r c => p.act c r) s

/-- Put a finite program in front of an arbitrary stream of future commands. -/
def stream : List C → (Nat → C) → Nat → C
  | [], tail, i => tail i
  | c::_, _, 0 => c
  | _::cs, tail, i+1 => stream cs tail i

theorem stream_append (u v : List C) (tail : Nat → C) :
    stream (u++v) tail = stream u (stream v tail) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem stream_after (u : List C) (tail : Nat → C) (i : Nat) :
    stream u tail (i+u.length) = tail i := by
  induction u with
  | nil => rfl
  | cons c u ih => exact ih

theorem execute_append (s : S) (u v : List C) :
    p.execute s (u++v) = p.execute (p.execute s u) v := List.foldl_append

private theorem advance_cons (s : S) (c : C) (u : List C) (tail : Nat → C) (k : Nat) :
    p.advance s (stream (c::u) tail) (k+1) = p.advance (p.act c s) (stream u tail) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [advance, ih, advance, stream]

theorem advance_execute (s : S) (u : List C) (tail : Nat → C) :
    p.advance s (stream u tail) u.length = p.execute s u := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih =>
    rw [List.length_cons, advance_cons, ih]
    rfl

/-- The whole unread stream survives when the finite prefix has been consumed. -/
theorem Ready.execute {p : Machine C S} {x : Row} {j : Int} {s : S}
    {u : List C} {tail : Nat → C} (h : p.Ready x j s (stream u tail)) (ok : p.Valid) :
    p.Ready (Rule30.run x (p.ticks*u.length)) (p.position j u.length) (p.execute s u) tail := by
  have result := h.run ok u.length
  rw [advance_execute, funext (stream_after u tail)] at result
  exact result

theorem program (ok : p.Valid) (s : S) (u : List C) (tail : Nat → C) :
    p.Ready (run (p.initial s (stream u tail)) (p.ticks*u.length))
      (p.position 0 u.length) (p.execute s u) tail :=
  (p.initialized ok s _).execute ok

/-- To the left of the program the background is a single command repeated
outwards. It depends on neither the initial state nor the program. -/
theorem initial_left (ok : p.Valid) (s : S) (u : List C) (idle : C) (i : Int)
    (hi : i < -(↑(u.length*p.width) : Int)) :
    p.initial s (stream u (fun _ => idle)) i =
      (p.command idle).testBit (p.width-1-(-i-1).toNat%p.width) := by
  have bound : u.length ≤ (-i-1).toNat / p.width :=
    (Nat.le_div_iff_mul_le ok.positive).mpr (by omega)
  have off := stream_after u (fun _ => idle) ((-i-1).toNat / p.width - u.length)
  rw [Nat.sub_add_cancel bound] at off
  simp only [initial, if_pos (by omega : i < 0), off]

theorem initial_right (s : S) (w : Nat → C) (i : Int) (hi : (p.size : Int) ≤ i) :
    p.initial s w i = false := by
  simp [initial, Nat.testBit_and, show ¬i < 0 by omega, show ¬i.toNat < p.size by omega]

/-- Use the project's finite-patch format. The two periods are fixed before
the loader chooses a state and a list of commands for the input word. -/
def encoding (ok : p.Valid) (idle : C) (load : List Bool → S × List C) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p.width => (p.command idle).testBit (p.width-1-i.val)),
    by simpa using ok.positive⟩
  right := ⟨[false], by decide⟩
  start := fun w => -(↑((load w).2.length*p.width) : Int)
  data := fun w =>
    let (s,u) := load w
    List.ofFn fun i : Fin (u.length*p.width+p.size) =>
      p.initial s (stream u (fun _ => idle)) (i.val - (↑(u.length*p.width) : Int))

theorem encoding_row (ok : p.Valid) (idle : C) (load : List Bool → S × List C) (w : List Bool) :
    (p.encoding ok idle load).row w =
      p.initial (load w).1 (stream (load w).2 (fun _ => idle)) := by
  funext i
  simp only [Encoding.row, encoding]
  split
  · rename_i hi
    rw [initial_left p ok (load w).1 (load w).2 idle i hi]
    have idx : (-i-1).toNat =
        (-(↑((load w).2.length*p.width) : Int)-i-1).toNat + (load w).2.length*p.width := by omega
    simp only [Period.read, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn,
      idx, Nat.add_mul_mod_self_right]
  · split
    · rename_i h
      rw [List.get_eq_getElem, List.getElem_ofFn]
      congr 1
      dsimp only
      omega
    · rename_i h
      simp only [List.length_ofFn] at h
      rw [initial_right p _ _ i (by omega)]
      simp [Period.read]

end Machine

namespace Trit
open Machine

/-- Representatives from `relay.machines()["trit"].programs()`, indexed by
the images of 0, 1 and 2. Commands 0, 1 and 2 are swap01, swap12 and merge. -/
def table : Fin 3 → Fin 3 → Fin 3 → List (Fin 3)
  | 0, 0, 0 => [2, 0, 2, 0]
  | 0, 0, 1 => [1, 2, 0, 1]
  | 0, 0, 2 => [1, 2, 0]
  | 0, 1, 0 => [2, 0, 1]
  | 0, 1, 1 => [0, 2, 0, 1, 0]
  | 0, 1, 2 => []
  | 0, 2, 0 => [2, 0]
  | 0, 2, 1 => [1]
  | 0, 2, 2 => [0, 2, 1, 0]
  | 1, 0, 0 => [0, 2, 0, 1]
  | 1, 0, 1 => [2, 0, 1, 0]
  | 1, 0, 2 => [0]
  | 1, 1, 0 => [1, 2, 0, 1, 0]
  | 1, 1, 1 => [2, 0, 2]
  | 1, 1, 2 => [1, 2]
  | 1, 2, 0 => [1, 0]
  | 1, 2, 1 => [2]
  | 1, 2, 2 => [0, 2, 1]
  | 2, 0, 0 => [0, 2, 0]
  | 2, 0, 1 => [0, 1]
  | 2, 0, 2 => [2, 1, 0]
  | 2, 1, 0 => [0, 1, 0]
  | 2, 1, 1 => [0, 2]
  | 2, 1, 2 => [2, 1]
  | 2, 2, 0 => [1, 2, 1, 0]
  | 2, 2, 1 => [1, 2, 1]
  | 2, 2, 2 => [2, 0, 2, 1]

private theorem table_ok : ∀ a b c : Fin 3, (table a b c).length ≤ 5 ∧
    ∀ s : Fin 3, trit.execute s (table a b c) = (if s=0 then a else if s=1 then b else c) := by
  decide +kernel

def letter (f : Fin 3 → Fin 3) := table (f 0) (f 1) (f 2)

/-- A single word realizes a given function on all three possible starting states. -/
theorem realize (f : Fin 3 → Fin 3) :
    (letter f).length ≤ 5 ∧ ∀ s, trit.execute s (letter f) = f s := by
  obtain ⟨short,correct⟩ := table_ok (f 0) (f 1) (f 2)
  refine ⟨short,fun s => (correct s).trans ?_⟩
  rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) s with rfl|rfl|rfl <;> rfl

theorem identity : letter id = [] := rfl

/-- The five-command bound is tight for this instruction set. Mapping
[0,1,2] to [0,1,1] requires five commands, even with arbitrary compilation. -/
theorem five_needed (u : List (Fin 3))
    (h : ∀ s, trit.execute s u = if s=0 then 0 else 1) : 5 ≤ u.length := by
  have miss : ∀ a b c d : Fin 3, ∀ k : Fin 5, ¬ ∀ s,
      trit.execute s ([a,b,c,d].take k.val) = if s=0 then 0 else 1 := by
    decide +kernel
  match u with
  | [] => exact False.elim (miss 0 0 0 0 0 h)
  | [a] => exact False.elim (miss a 0 0 0 1 h)
  | [a,b] => exact False.elim (miss a b 0 0 2 h)
  | [a,b,c] => exact False.elim (miss a b c 0 3 h)
  | [a,b,c,d] => exact False.elim (miss a b c d 4 h)
  | _::_::_::_::_::_ => simp

variable {α : Type} (δ : α → Fin 3 → Fin 3)

/-- The compiler depends only on the transition table and input word. -/
def compile (u : List α) : List (Fin 3) := u.flatMap (fun a => letter (δ a))

def eval (s : Fin 3) (u : List α) : Fin 3 := u.foldl (fun r a => δ a r) s

theorem length_le (u : List α) : (compile δ u).length ≤ 5*u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    unfold compile at *
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have short := (realize (δ a)).1
    omega

theorem execute_compile (s : Fin 3) (u : List α) :
    trit.execute s (compile δ u) = eval δ s u := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    rw [show compile δ (a::u) = letter (δ a) ++ compile δ u by rfl,
      execute_append, (realize (δ a)).2, ih]
    rfl

/-- At a letter boundary the remaining input and the arbitrary command tail
are still present in full. No right tail is consulted by the transition. -/
theorem checkpoint (s : Fin 3) (u v : List α) (tail : Nat → Fin 3) :
    trit.Ready
      (run (trit.initial s (stream (compile δ (u++v)) tail)) (216*(compile δ u).length))
      (-110*↑(compile δ u).length) (eval δ s u) (stream (compile δ v) tail) := by
  rw [show compile δ (u++v) = compile δ u ++ compile δ v from List.flatMap_append,
    stream_append, ← execute_compile]
  have pos (n : Nat) : trit.position 0 n = -110 * (n : Int) := by
    change 0 + ↑n*((216 : Int)-326) = _
    omega
  have result := trit.program trit_valid s (compile δ u) (stream (compile δ v) tail)
  rw [pos] at result
  exact result

/-- The two physical probes return 00, 01 and 10 in state order. -/
def probes (x : Row) (j : Int) : Bool × Bool := (x (j+1), !(x (j+12)))

def bits : Fin 3 → Bool × Bool
  | 0 => (false,false)
  | 1 => (false,true)
  | 2 => (true,false)

def decode (b : Bool × Bool) : Fin 3 := if b.1 then 2 else if b.2 then 1 else 0

theorem decode_bits (s : Fin 3) : decode (bits s) = s := by decide +revert

theorem read_register {x : Row} {j : Int} {s : Fin 3} (h : Has x j 16 (trit.state s)) :
    probes x j = bits s := by
  have ok : ∀ a : Fin 3, ((trit.state a).testBit 1, !(trit.state a).testBit 12) = bits a := by
    decide +kernel
  rw [probes, ← ok s, h 1 (by decide), h 12 (by decide)]
  rfl

/-- The repeating command beyond the finite input is always swap01. -/
def seed (s : Fin 3) (u : List α) : Row :=
  trit.initial s (stream (compile δ u) (fun _ => 0))

/-- The same 326-cell left background and blank right background suffice
for every automaton and every input. Only the finite patch varies. -/
theorem tails (s : Fin 3) (w : List α) :
    (∀ i : Int, i < -326*↑(compile δ w).length →
      seed δ s w i = (trit.command 0).testBit (325-(-i-1).toNat%326)) ∧
    (∀ i : Int, 16 ≤ i → seed δ s w i = false) := by
  constructor
  · intro i hi
    exact trit.initial_left trit_valid s (compile δ w) 0 i
      (by change i < -(↑((compile δ w).length*326) : Int); omega)
  · exact fun i hi => trit.initial_right s _ i hi

/-- Read after any prefix, without altering the seed to remove its suffix. -/
theorem readout (s : Fin 3) (u v : List α) :
    probes (run (seed δ s (u++v)) (216*(compile δ u).length))
      (-110*↑(compile δ u).length) = bits (eval δ s u) :=
  read_register (checkpoint δ s u v (fun _ => 0)).reg

theorem every_prefix (s : Fin 3) (w : List α) (k : Nat) :
    let n := (compile δ (w.take k)).length
    probes (run (seed δ s w) (216*n)) (-110*↑n) = bits (eval δ s (w.take k)) := by
  simpa only [List.take_append_drop] using readout δ s (w.take k) (w.drop k)

/-- A three-state deterministic automaton, with any acceptance test, on
any finite word. The final state is read at a scheduled tick. -/
theorem automaton (s : Fin 3) (accept : Fin 3 → Bool) (w : List α) :
    let n := (compile δ w).length
    accept (decode (probes (run (seed δ s w) (216*n)) (-110*↑n))) = accept (eval δ s w) := by
  have last := readout δ s w []
  rw [List.append_nil] at last
  dsimp only
  rw [last, decode_bits]

end Trit

namespace Cycle

/-- Command zero on the shorter cycle machine is increment modulo three. -/
theorem increment (s : Fin 3) (k : Nat) :
    (cycle.advance s (fun _ => 0) k).val = (s.val+k)%3 := by
  have next : ∀ a : Fin 3, (cycle.act 0 a).val = (a.val+1)%3 := by decide +kernel
  induction k with
  | zero => simpa only [Machine.advance, Nat.add_zero] using (Nat.mod_eq_of_lt s.isLt).symm
  | succ k ih => rw [Machine.advance, next, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- One fixed periodic left tail drives the counter for arbitrarily many
increments. The register is read with the same probes as the trit machine. -/
theorem counter (s : Fin 3) (k : Nat) :
    Trit.probes (run (cycle.initial s (fun _ => 0)) (144*k)) (-74*↑k) =
      Trit.bits ⟨(s.val+k)%3, by omega⟩ := by
  have at_k := (cycle.orbit cycle_valid s (fun _ => 0) k).reg
  have pos : cycle.position 0 k = -74 * (k : Int) := by
    change 0 + ↑k*((144 : Int)-218) = _
    omega
  rw [pos] at at_k
  have val : cycle.advance s (fun _ => 0) k = ⟨(s.val+k)%3, by omega⟩ :=
    Fin.ext (increment s k)
  rw [val] at at_k
  exact Trit.read_register at_k

end Cycle
end Rule30.Packet
