import Rule30.PentaCounter

/-! Doubling weights give upper and lower bounds on each wing. -/
namespace Rule30.Penta.Counter
set_option Elab.async false

def weight : Letter → Nat
  | .L => 1
  | .R => 3
  | .U => 2
  | .V => 4

def mass : List Letter → Nat
  | [] => 0
  | d::w => weight d + mass w

theorem mass.add (w v : List Letter) : mass (w++v) = mass w + mass v := by
  induction w with
  | nil => simp [mass]
  | cons d w ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem mass.expand (b : Bool) (w : List Letter) :
    mass (w.flatMap (Counter.expand b)) = 2 * mass w := by
  have h (d : Letter) : mass (Counter.expand b d) = 2 * weight d := by
    cases b <;> cases d <;> rfl
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.flatMap_cons]
    rw [mass.add,h,ih,mass,Nat.mul_add]

theorem mass.numeral (b : Bool) (n : Nat) :
    mass (Counter.numeral b n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Counter.numeral,mass.expand,ih,Nat.pow_succ,Nat.mul_comm]

theorem width (b : Bool) (n : Nat) :
    (numeral b n).length ≤ 2^n ∧ 2^n ≤ 4*(numeral b n).length := by
  rw [←mass.numeral b n]
  generalize numeral b n = w
  induction w with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons d w ih =>
    have e : mass (d::w) = weight d + mass w := rfl
    rw [e,List.length_cons]
    cases d <;> simp only [weight] <;> omega

variable {Q : Type}

theorem input_length (s : Two.Config Q) :
    (input s).length =
      2*((numeral false s.x).length + (numeral false s.y).length) + 6 := by
  simp only [input,block,wing,run,middle,mirror,List.length_append,
    List.length_map,List.length_reverse,List.length_cons,List.length_nil]
  omega

theorem input_bound (s : Two.Config Q) :
    (input s).length ≤ 2*(2^s.x + 2^s.y) + 6 := by
  rw [input_length]
  have := (width false s.x).1
  have := (width false s.y).1
  omega

theorem alphabet_length (n : Nat) : (alphabet n).length = 46*n := by
  have h (s : List (Fin n)) : (s.flatMap page).length = 46*s.length := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.flatMap_cons,List.length_append,show (page i).length=46 by rfl,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [alphabet,h,List.length_ofFn]

theorem output_length (p : Program Q) (q : Bool) (a : Symbol Q) :
    ((controller p).output q a).length ≤ 3 := by
  change ((rule p a).output q).length ≤ 3
  have growth (j : Q) (r : Bool) (c : Cell) : ((increase j r c).output q).length ≤ 3 := by
    cases c with
    | value b d => cases b <;> cases d <;> exact Nat.le_of_ble_eq_true rfl
    | _ => exact Nat.le_of_ble_eq_true rfl
  have small (i : Q) (r : Bool) (c : Cell) : ((test i r c).output q).length ≤ 3 := by
    cases c with
    | value b d => cases d <;> exact Nat.le_of_ble_eq_true rfl
    | _ => cases q <;> exact Nat.le_of_ble_eq_true rfl
  cases a with
  | answer => exact Nat.le_refl _
  | pending => exact Nat.le_of_ble_eq_true rfl
  | current i r c =>
    rw [rule]
    cases p i with
    | halt => exact Nat.zero_le _
    | incX j => cases r <;> first | exact growth j false c | exact Nat.le_of_ble_eq_true rfl
    | incY j => cases r <;> first | exact growth j true c | exact Nat.le_of_ble_eq_true rfl
    | decX => cases r <;> first | exact small i false c | exact Nat.le_of_ble_eq_true rfl
    | decY => cases r <;> first | exact small i true c | exact Nat.le_of_ble_eq_true rfl

end Rule30.Penta.Counter
