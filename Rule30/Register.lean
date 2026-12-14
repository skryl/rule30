import Rule30.Commands

/-! An eight-cell, two-bit register controlled by a finite sequence of
two-bit pulses. Both operand bits are physical data. The pulse program
can be chosen independently of their values. -/
namespace Rule30.Register
open Carrier Commands

def word (a b : Bool) : Nat := (if a then 61 else 9) + (if b then 128 else 0)

def Loaded (x : Row) (r : Nat) := ∀ i : Nat, i < 8 → x (i+1) = r.testBit i

def inject (r : Nat) (q : Op) := (r <<< 2) ||| (q.1.toNat + 2*q.2.toNat)

def tick (r : Nat) (q : Op) :=
  let z := inject r q
  (z ^^^ ((z >>> 1) ||| (z >>> 2))) &&& 255

variable {x : Row} {r s t : Nat} {a b : Bool} {qs rs : List Op}

private theorem pad (h : Loaded x r) (q : Op) (hq : pair x 0 = q) (i : Nat) (hi : i < 10) :
    (inject r q).testBit i = x (i-1 : Int) := by
  have sm : q.1.toNat + 2*q.2.toNat < 2^2 := by cases q with | mk a b => cases a <;> cases b <;> decide
  rw [inject, Nat.testBit_or, Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    simp
    rw [← hq]
    simp [pair, Nat.testBit_zero, Bool.toNat]
    cases x (-1) <;> decide
  | 1 =>
    rw [← hq]
    simp [pair]
    cases h1 : x (-1) <;> cases h2 : x 0 <;> decide
  | j+2 =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show (j : Int)+2-1 = j+1 by omega, h j (by omega)]

theorem Loaded.tick (h : Loaded x r) (q : Op) (hq : pair x 0 = q) :
    Loaded (ray x 1) (Register.tick r q) := by
  intro i hi
  have lo : (255:Nat).testBit i = true := by
    rw [show 255 = 2^8-1 by decide, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [Register.tick, Nat.testBit_and, lo, Bool.and_true, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight]
  rw [pad h q hq _ (by omega), pad h q hq _ (by omega), pad h q hq _ (by omega), advance]
  simp only [ray, run, Int.ofNat_zero, Int.sub_zero, localRule]
  congr 2 <;> first | omega | (congr 1 <;> omega)

structure Ready (x : Row) (qs : List Op) (t r : Nat) : Prop where
  left : Agree 0 x (program qs t)
  data : Loaded x r

theorem Ready.next {q : Op} (h : Ready x (q::qs) t r) :
    Ready (ray x 1) qs (t+1) (tick r q) := by
  have l := h.left
  rw [program] at l
  refine ⟨fun j hj => (l.after _ _ hj).trans (advance_undo q _ j hj), h.data.tick q ?_⟩
  rw [show pair x 0 = pair (undo q (program qs (t+1))) 0 by
    unfold pair; rw [l _ (by decide), l _ (by decide)], Commands.prepared, back]

def applyOps (r : Nat) (qs : List Op) := qs.foldl tick r

/-- Execute any prefix in situ, retaining the complete suffix. -/
theorem Ready.run (h : Ready x (qs++rs) t r) :
    Ready (ray x qs.length) rs (t+qs.length) (applyOps r qs) := by
  induction qs generalizing x t r with
  | nil => rwa [List.length_nil, Nat.add_zero, show ray x 0 = x by funext j; simp [ray, run]]
  | cons q qs ih =>
    rw [List.cons_append] at h
    rw [List.length_cons, show qs.length+1 = 1+qs.length by omega, add,
      show t+(1+qs.length) = t+1+qs.length by omega]
    exact ih h.next

/-- A digit names a pair with its first coordinate in the low bit. -/
def pulses (digits : String) : List Op :=
  digits.toList.map fun c => (c == '1' || c == '3', c == '2' || c == '3')

/-- Bits of g give the truth table on 00,10,01,11, in that order. -/
def eval (g : Fin 16) (a b : Bool) := g.val.testBit (a.toNat+2*b.toNat)

def aux (g : Fin 16) (a : Bool) : Bool :=
  match g.val with
  | 3 | 12 => a
  | 6 | 9 => !a
  | _ => false

/-- Instructions found by searching all joint transitions of four input
states. Prefer clearing the first register when it is possible. -/
def instruction (g : Fin 16) : List Op := pulses (match g.val with
  | 0 => "120122"
  | 1 => "000122"
  | 2 => "0120122"
  | 3 => "22"
  | 4 => "22000122"
  | 5 => "0101122"
  | 6 => "2"
  | 7 => "0332222"
  | 8 => "2000122"
  | 9 => "222"
  | 10 => "0131222"
  | 11 => "20332222"
  | 12 => "2222"
  | 13 => "012222"
  | 14 => "0003322"
  | _ => "12222")

theorem bounded (g : Fin 16) :
    1 ≤ (instruction g).length ∧ (instruction g).length ≤ 8 := by decide +revert +kernel

theorem table (g : Fin 16) (u v : Bool) :
    applyOps (word u v) (instruction g) = word (aux g u) (eval g u v) := by
  decide +revert +kernel

theorem Ready.gate (g : Fin 16) (h : Ready x (instruction g ++ rs) t (word a b)) :
    Ready (ray x (instruction g).length) rs (t+(instruction g).length)
      (word (aux g a) (eval g a b)) := by
  rw [← table]
  exact h.run

/-- The code contains copies of the first operand at 3, 5 and 6.
The high register, containing the result, is at 8. -/
theorem Loaded.result (h : Loaded x (word a b)) : x 8 = b := by
  have table (u v : Bool) : (word u v).testBit 7 = v := by decide +revert
  exact (h 7 (by decide)).trans (table a b)

theorem Loaded.first (h : Loaded x (word a b)) : x 3 = a := by
  have table (u v : Bool) : (word u v).testBit 2 = u := by decide +revert
  exact (h 2 (by decide)).trans (table a b)

def fields (a b : Bool) := List.ofFn fun i : Fin 8 => (word a b).testBit i.val

def encoder (src : List Bool → List Op) :=
  assembly (fun w => src (w.drop 2))
    (fun w => fields (w[0]?.getD false) (w[1]?.getD false))

theorem initial (src : List Bool → List Op) (w : List Bool) (u v : Bool) :
    Ready ((encoder src).row (u::v::w)) (src w) 0 (word u v) := by
  constructor
  · exact assembly_left _ _ _
  · intro i hi
    unfold encoder
    rw [assembly_right _ _ _ i (by simp [fields, hi])]
    simp only [fields, List.getElem_ofFn, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

def sequence (gs : List (Fin 16)) := gs.flatMap instruction

def effect (gs : List (Fin 16)) (u v : Bool) :=
  gs.foldl (fun z g => (aux g z.1, eval g z.1 z.2)) (u,v)

theorem compose (gs : List (Fin 16)) (u v : Bool) :
    applyOps (word u v) (sequence gs) = word (effect gs u v).1 (effect gs u v).2 := by
  induction gs generalizing u v with
  | nil => rfl
  | cons g gs ih =>
    rw [sequence, List.flatMap_cons, applyOps, List.foldl_append]
    have e := table g u v
    unfold applyOps at e
    rw [e]
    exact ih _ _

/-- A program of any length. After a prefix, the next command is ready
and both registers represent the predicted state. -/
theorem computer (gs rest : List (Fin 16)) (u v : Bool) :
    let x := (encoder (fun _ => sequence (gs++rest))).row [u,v]
    let ticks := (sequence gs).length
    let out := effect gs u v
    Ready (ray x ticks) (sequence rest) ticks (word out.1 out.2) := by
  have h := initial (fun _ => sequence (gs++rest)) [] u v
  rw [sequence, List.flatMap_append] at h
  have r := h.run
  rw [Nat.zero_add] at r
  dsimp only
  rw [← compose, sequence, List.flatMap_append]
  exact r

end Rule30.Register
