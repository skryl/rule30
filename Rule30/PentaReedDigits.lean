import Rule30.PentaVeilSlot

/-! Separate the residue that selects one raw cell from a copy of
the current time code. Octal digit 1 cannot occur in a residue. -/
namespace Rule30.Penta.Reed
open Veil
set_option Elab.async false

def gap := scan (fun d => decide (d≠1))
def join (n z r : Nat) := r+8^n*(1+8*z)
def Clean (n r : Nat) : Prop := r<8^n ∧ ∀ z,gap (join n z r)=n

theorem first (z : Nat) : gap (1+8*z)=0 := by
  rw [gap,scan_low _ (d:=1) (by decide)]
  simp

theorem blank : Clean 0 0 := by
  refine ⟨by decide,fun z => ?_⟩
  rw [join,Nat.pow_zero,Nat.one_mul,Nat.zero_add,first]

theorem Clean.cons {n r : Nat} (a : Clean n r) {d : Nat} (u : d<8) (v : d≠1) :
    Clean (n+1) (d+8*r) := by
  refine ⟨by rw [Nat.pow_succ];have := a.1;omega,fun z => ?_⟩
  have h : 0<join n z r := by
    have g : 0<8^n := Nat.pow_pos (by decide)
    rw [join];have e := Nat.mul_pos g (show 0<1+8*z by omega);omega
  have g : join (n+1) z (d+8*r)=d+8*join n z r := by
    rw [join,join,Nat.pow_succ,Nat.mul_comm (8^n) 8,Nat.mul_assoc,Nat.mul_add];omega
  have b := a.2 z
  unfold gap at b ⊢
  rw [g,scan,dif_pos (by omega),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt u,Nat.zero_add,b,
    if_pos (decide_eq_true v)]

theorem Clean.pad {n r : Nat} (a : Clean n r) : Clean (n+1) (8*r) := by
  simpa using a.cons (d:=0) (by decide) (by decide)

theorem odd_price (m : Nat) : paid m=3 ∨ paid m=7 := by unfold paid;split <;> simp

theorem zero_slot (m : Nat) (M : Key) (d : Bool) :
    digit m M d=2 ∨ digit m M d=4 ∨ digit m M d=6 := by
  by_cases a : m=0 <;> by_cases b : d=M 0 <;> simp [digit,a,b]

theorem body (m : Nat) (M : Key) (w : List Bool) :
    Clean (w.length+1) (paint m M w) := by
  induction w generalizing m M with
  | nil => exact blank.pad
  | cons d w ih =>
    have := zero_slot m M d
    rw [paint,List.length_cons]
    exact (ih (m-1) (tail M)).cons (by omega) (by omega)

def off (k : Nat) (w : List Bool) := if w=[] then 0 else 8^k

theorem ready (m k : Nat) (M : Key) (w : List Bool) :
    Clean (k+w.length+1) (face m k M w+off k w) := by
  induction k generalizing m M with
  | zero =>
    cases w with
    | nil => exact blank.pad
    | cons d w =>
      have := zero_slot m M d
      rw [face,paint,off,if_neg (by simp),Nat.pow_zero,Nat.add_right_comm (digit m M d),
        Nat.zero_add,List.length_cons]
      exact (body (m-1) (tail M) w).cons (d:=digit m M d+1) (by omega) (by omega)
  | succ k ih =>
    have h : off (k+1) w=8*off k w := by
      rw [off,off,Nat.pow_succ];split <;> omega
    have := odd_price m
    rw [face,h,Nat.add_assoc (paid m),←Nat.mul_add,show k+1+w.length=k+w.length+1 by omega]
    exact (ih (m-1) (tail M)).cons (by omega) (by omega)

theorem due_succ (m e : Nat) (l : m≤e+1) :
    due m (e+1) 1=paid m+8*due (m-1) e 1 := by
  have a := due_eq m (e+1) 1 l (by decide)
  have b := due_eq (m-1) e 1 (by omega) (by decide)
  rw [Nat.add_sub_cancel,period,Nat.pow_succ] at a
  rw [Nat.add_sub_cancel,period] at b
  have := rotate m
  omega

theorem mask (m e : Nat) (h : m≤e) :
    Clean (e+1) (due m e 1) := by
  induction e generalizing m with
  | zero =>
    have : m=0 := by omega
    subst m
    exact blank.cons (d:=3) (by decide) (by decide)
  | succ e ih =>
    have := odd_price m
    rw [due_succ m e h]
    exact (ih (m-1) (by omega)).cons (by omega) (by omega)

theorem number {n r : Nat} (a : Clean n r) (z : Nat) :
    join n z r / 8^(gap (join n z r)+1) = z := by
  rw [a.2,join,Nat.pow_succ,←Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt a.1,
    Nat.zero_add,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by decide),Nat.zero_add]

theorem ordered {n n' r z z' : Nat} (a : r<8^n) (g : n≤n') (h : z<z') (r' : Nat) :
    join n z r < join n' z' r' := by
  have u : 8^n≤8^n' := Nat.pow_le_pow_right (by decide) g
  have d : 2+8*z≤1+8*z' := by omega
  have v := Nat.mul_le_mul u d
  rw [show 2+8*z=1+(1+8*z) by omega,Nat.mul_add (8^n) 1,Nat.mul_one] at v
  rw [join,join];omega

end Rule30.Penta.Reed
