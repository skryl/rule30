import Rule30.Carrier

/-!
A program for a register moving left at speed one. Each instruction
is a pair of bits to its left. Reconstructing the past of the carrier
allows an arbitrary finite sequence of instructions, independent of
the register's initial contents and the entire row to its right.
-/
namespace Rule30.Commands
open Carrier

abbrev Op := Bool × Bool

/-- The state of the two command cells, measured at offset k to the left. -/
def pair (x : Row) (k : Nat) : Op := (x (-(k:Int)-1), x (-(k:Int)))

def pull (y : Bool) (u : Op) : Op := (localRule y u.1 u.2, u.1)

private theorem inverse (x : Row) (k : Nat) :
    pair x (k+1) = pull (ray x 1 (-(k:Int))) (pair x k) := by
  rw [show ray x 1 (-(k:Int)) = localRule (x (-↑k-2)) (x (-↑k-1)) (x (-↑k)) by
    rw [advance]; simp [ray, run]]
  simp only [pair, pull, localRule, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  congr 2 <;> omega

def back (y : Nat → Bool) (q : Op) : Nat → Op
  | 0 => q
  | k+1 => pull (y k) (back y q k)

theorem back_at (x : Row) (b : Nat) (y : Nat → Bool)
    (h : ∀ k : Nat, ray x 1 (-↑(b+k)) = y k) (m : Nat) :
    pair x (b+m) = back y (pair x b) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, inverse, h, back, ih]

def edge (t k : Nat) := ray background t (-↑k)

private theorem reduce (t : Nat) : ray background t = ray background (t%4) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < 4
    · rw [Nat.mod_eq_of_lt lt]
    · conv => lhs; rw [show t = 4+(t-4) by omega, add, cycle, ih (t-4) (by omega)]
      rw [show (t-4)%4 = t%4 by omega]

/-- Reversing one period of any carrier phase synchronizes all four
possible incoming pairs. Only this small truth table needs computation. -/
private theorem synchronizes (t : Nat) (u v : Op) (m : Nat) (hm : 28 ≤ m) :
    back (edge t) u m = back (edge t) v m := by
  have table (s : Fin 4) (a b : Bool) :
      back (edge s.val) (a,b) 28 = back (edge s.val) (false,false) 28 := by
    decide +revert +kernel
  have reduceEdge : edge t = edge (t%4) := by funext k; unfold edge; rw [reduce t]
  rw [reduceEdge]
  induction hm with
  | refl =>
    let s : Fin 4 := ⟨t%4, by omega⟩
    exact (table s u.1 u.2).trans (table s v.1 v.2).symm
  | step _ ih => rw [back, back, ih]

def Tail (x : Row) (n t : Nat) :=
  ∀ k : Nat, 28*n ≤ k → x (-↑k) = edge t k

/-- The inverse step needs at most 28 additional cells of finite patch. -/
theorem restore {x : Row} {n t : Nat} (h : Tail (ray x 1) n (t+1)) : Tail x (n+1) t := by
  intro k hk
  let b := 28*n
  have bg (i : Nat) : edge (t+1) (b+i) = edge (t+1) i :=
    periodic _ _ _ (by unfold b; omega)
  have left (i : Nat) : ray x 1 (-↑(b+i)) = edge (t+1) i :=
    (h _ (Nat.le_add_right _ _)).trans (bg i)
  have right (i : Nat) : ray (ray background t) 1 (-↑(b+i)) = edge (t+1) i := by
    rw [← add]
    exact bg i
  have ge : b+28 ≤ k := by unfold b; omega
  have e := (back_at x b _ left (k-b)).trans
    ((synchronizes _ _ _ _ (by omega)).trans (back_at _ b _ right (k-b)).symm)
  rw [Nat.add_sub_of_le (show b ≤ k by omega)] at e
  exact congrArg Prod.snd e

def undo (q : Op) (y : Row) : Row :=
  fun j => (back (fun k => y (-↑k)) q (-j).toNat).2

theorem prepared (q : Op) (y : Row) (k : Nat) :
    pair (undo q y) k = back (fun i => y (-↑i)) q k := by
  unfold pair undo
  rw [show (-(-↑k-1 : Int)).toNat = k+1 by omega, show (-(-↑k : Int)).toNat = k by omega]
  rw [back, pull]

theorem advance_undo (q : Op) (y : Row) : Agree 0 (ray (undo q y) 1) y := by
  intro j hj
  let k := (-j).toNat
  have eq := inverse (undo q y) k
  rw [prepared, prepared, back, pull, pull] at eq
  have e := congrArg Prod.fst eq
  simp only [localRule, Bool.xor_left_inj] at e
  rw [show -(k:Int) = j by unfold k; omega] at e
  exact e.symm

/-- Reconstruct the program backwards, terminating at the phase the
undisturbed carrier would have had after the last instruction. -/
def program : List Op → Nat → Row
  | [], t => ray background t
  | q::qs, t => undo q (program qs (t+1))

theorem tail (qs : List Op) (t : Nat) : Tail (program qs t) qs.length t := by
  induction qs generalizing t with
  | nil => intro k _; rfl
  | cons q qs ih =>
    rw [List.length_cons, program]
    apply restore
    intro k hk
    exact (advance_undo q _ _ (by omega)).trans (ih (t+1) k hk)

def act (q : Op) (b : Bool) := localRule q.1 q.2 b

def execute (qs : List Op) (b : Bool) := qs.foldl (fun v q => act q v) b

variable {x : Row} {t : Nat}

theorem split (qs rs : List Op) (h : Agree 0 x (program (qs++rs) t)) :
    Agree 0 (ray x qs.length) (program rs (t+qs.length)) ∧
    ray x qs.length 1 = execute qs (x 1) := by
  induction qs generalizing x t with
  | nil => simpa [execute, ray, run, show ray x 0 = x by funext i; simp [ray, run]]
  | cons q qs ih =>
    rw [List.cons_append, program] at h
    have next : Agree 0 (ray x 1) (program (qs++rs) (t+1)) :=
      fun j hj => (h.after 1 j hj).trans (advance_undo q _ j hj)
    have e : pair x 0 = q := by
      rw [show pair x 0 = pair (undo q (program (qs++rs) (t+1))) 0 by
            unfold pair; rw [h _ (by decide), h _ (by decide)], prepared, back]
    have v : ray x 1 1 = act q (x 1) := by
      rw [advance, ← e]
      simp [act, ray, run, pair]
    rw [List.length_cons, show qs.length+1 = 1+qs.length by omega, add,
        show t+(1+qs.length) = t+1+qs.length by omega]
    simpa [execute, v] using ih next

/-- The idle carrier preserves any register value every four ticks,
even when it takes over partway through its cycle. -/
theorem hold (h : Agree 0 x (ray background t)) (k : Nat) :
    ray x (4*k) 1 = x 1 := by
  let y := ray background t
  have zeroAt (i : Nat) : ray y i 0 = false := by unfold y; rw [← add, zero]
  have delta (i : Nat) : (ray x i 1 ^^ ray y i 1) = (x 1 ^^ y 1) := by
    induction i with
    | zero => simp [ray, run]
    | succ i ih =>
      change Agree 0 x y at h
      rw [advance, advance, h.after i _ (show (1:Int)-2 ≤ 0 by decide),
        h.after i _ (show (1:Int)-1 ≤ 0 by decide), show (1:Int)-1 = 0 by decide, zeroAt]
      simpa [localRule, Bool.xor_assoc, Bool.xor_left_comm] using ih
  have eq : ray y (4*k) = y := by
    induction k with
    | zero => funext j; simp [ray, run]
    | succ k ih =>
      rw [Nat.mul_succ, add, ih]
      unfold y
      rw [← add, Nat.add_comm, add, cycle]
  have e := delta (4*k)
  rwa [eq, Bool.xor_left_inj] at e

theorem result (qs : List Op) (h : Agree 0 x (program qs t)) (k : Nat) :
    ray x (qs.length+4*k) 1 = execute qs (x 1) := by
  obtain ⟨done, value⟩ := split qs [] (t := t) (x := x) (by simpa)
  rw [program] at done
  rw [add, hold done, value]

/-! Build the initial row in quadratic time by storing one row per layer. -/

def layer (q : Op) : List Bool → List Bool
  | [] => []
  | b::bs => q.2 :: layer (pull b q) bs

private theorem shift (f : Nat → Bool) (q : Op) (k : Nat) :
    back f q (k+1) = back (fun i => f (i+1)) (pull (f 0) q) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [back, ih, back]

private theorem layer_ok (q : Op) (f : Nat → Bool) (n : Nat) :
    layer q (List.ofFn fun i : Fin n => f i.val) =
      List.ofFn fun i : Fin n => (back f q i.val).2 := by
  induction n generalizing q f with
  | zero => simp [layer]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, layer]
    simp only [Fin.val_zero, Fin.val_succ, shift]
    exact congrArg (q.2 :: ·) (ih (pull (f 0) q) (fun i => f (i+1)))

def emit (qs : List Op) (t n : Nat) :=
  qs.foldr layer (List.ofFn fun i : Fin n => edge ((t+qs.length)%4) i.val)

theorem emit_eq (qs : List Op) (t n : Nat) :
    emit qs t n = List.ofFn fun i : Fin n => program qs t (-↑i.val) := by
  induction qs generalizing t with
  | nil =>
    simp only [emit, List.foldr_nil, List.length_nil, Nat.add_zero, program, edge, ← reduce t]
  | cons q qs ih =>
    rw [show emit (q::qs) t n = layer q (emit qs (t+1) n) by
      simp only [emit, List.foldr_cons, List.length_cons,
        show t+(qs.length+1) = t+1+qs.length by omega]]
    rw [ih, layer_ok q (fun i => program qs (t+1) (-↑i)) n]
    simp [program, undo]

def control (f : Bool → Bool) : Op :=
  (f false ^^ (f false == f true), f false == f true)

theorem control_spec (f : Bool → Bool) (b : Bool) : act (control f) b = f b := by
  cases b <;> cases h : f false <;> cases e : f true <;> simp [control, act, localRule, h, e]

def instructions (f : Bool → Bool → Bool) (w : List Bool) :=
  w.map fun c => control (fun a => f a c)

theorem executes (f : Bool → Bool → Bool) (w : List Bool) (a : Bool) :
    execute (instructions f w) a = w.foldl f a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    simp only [instructions, List.map_cons, execute, List.foldl_cons, control_spec]
    exact ih _

/-- Join the program and any data supplied independently on its right. -/
def assembly (ops : List Bool → List Op) (data : List Bool → List Bool) : Encoding where
  start w := 1 - 28*((ops w).length : Int)
  data w := (emit (ops w) 0 (28*(ops w).length)).reverse ++ data w
  left := ⟨List.ofFn fun k : Fin 28 => background (-↑k.val), by simp⟩
  right := ⟨[false], by decide⟩

variable (ops : List Bool → List Op) (data : List Bool → List Bool)

theorem assembly_left (w : List Bool) :
    Agree 0 ((assembly ops data).row w) (program (ops w) 0) := by
  intro j hj
  simp only [Encoding.row, assembly, emit_eq, List.length_append, List.length_reverse,
    List.length_ofFn, List.get_eq_getElem]
  split
  · rename_i lo
    have e := tail (ops w) 0 (-j).toNat (by omega)
    simp only [edge, ray, run, Int.ofNat_zero, Int.sub_zero] at e
    rw [show -(↑(-j).toNat : Int) = j by omega] at e
    rw [e]
    simp only [Period.read, List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, background]
    congr 2 <;> omega
  · rw [dif_pos (by omega), List.getElem_append_left (by simp only [List.length_reverse, List.length_ofFn]; omega),
      List.getElem_reverse, List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 1
    omega

theorem assembly_right (w : List Bool) (k : Nat) (hk : k < (data w).length) :
    (assembly ops data).row w (k+1) = (data w)[k] := by
  simp only [Encoding.row, assembly, emit_eq, List.length_append, List.length_reverse,
    List.length_ofFn, List.get_eq_getElem]
  rw [if_neg (by omega), dif_pos (by omega),
      List.getElem_append_right (by simp only [List.length_reverse, List.length_ofFn]; omega)]
  congr 1
  simp only [List.length_reverse, List.length_ofFn]
  omega

def encoding (f : Bool → Bool → Bool) : Encoding :=
  assembly (fun w => instructions f w.tail) (fun w => [w.headD false])

variable (f : Bool → Bool → Bool) (w : List Bool) (a : Bool)

theorem patch : ((encoding f).data (a::w)).length = 28*w.length + 1 := by
  simp [encoding, assembly, emit_eq, instructions]

theorem init : Agree 0 ((encoding f).row (a::w)) (program (instructions f w) 0) :=
  assembly_left _ _ _

theorem data_bit : (encoding f).row (a::w) 1 = a :=
  assembly_right (fun w => instructions f w.tail) (fun w => [w.headD false]) (a::w) 0
    (by simp)

/-- A binary fold, checked at *every* partial result. The remaining
instructions are literal cells on the same evolving row. -/
theorem scan (u v : List Bool) :
    run ((encoding f).row (a::(u++v))) u.length (1-u.length) = u.foldl f a := by
  have h := init f (u++v) a
  rw [show instructions f (u++v) = instructions f u ++ instructions f v by
    simp [instructions]] at h
  have eq := (split _ _ h).2
  rw [data_bit, executes, show (instructions f u).length = u.length by simp [instructions]] at eq
  exact eq

theorem output (k : Nat) :
    run ((encoding f).row (a::w)) (w.length+4*k) (1-↑(w.length+4*k : Nat)) =
      w.foldl f a := by
  have eq := result _ (init f w a) k
  rw [data_bit, executes, show (instructions f w).length = w.length by simp [instructions]] at eq
  exact eq

end Rule30.Commands
