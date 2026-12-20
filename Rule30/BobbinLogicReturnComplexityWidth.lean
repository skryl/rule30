import Rule30.BobbinLogicReturnComplexityNand

/-! A bound for the fully expanded number of input bits.
Logarithmic-depth formula families have polynomial length here,
without using a DAG or arithmetic operations in the input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
open Action (rep inv)
open Branch (lever)
set_option Elab.async false

def Pair.width (p : Pair) := p.go.length+p.back.length

theorem Pair.link_width (p q : Pair) : (p.link q).width=p.width+q.width := by
  simp only [width,link,List.length_append];omega

theorem Pair.flip_width (p : Pair) : p.flip.width=p.width := Nat.add_comm _ _

theorem Pair.bracket_width (p q : Pair) : (p.bracket q).width=2*p.width+2*q.width := by
  rw [bracket,link_width,link_width,link_width,flip_width,flip_width]
  omega

theorem copies (w : Tape) (i : Nat) : (rep w i).length=i*w.length := by
  induction i with
  | zero => rw [rep,List.length_nil,Nat.zero_mul]
  | succ i ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem atom_width (h : Nat) (b : Pin) (u : Tape) :
    (atom h b u).width=5^h*u.length := by
  simp only [atom,Pair.width,bank,List.length_map,inv,copies]
  rw [Nat.add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Nat.pow_pos (show 0<5 by decide))]

theorem pulled (u : Tape) : (u.flatMap lever).length=6*u.length := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        (show ∀d,(lever d).length=6 by decide +kernel) d]
    omega

theorem layer_size (u : Tape) (i : Nat) :
    (layers lever i u).length=6^i*u.length := by
  induction i with
  | zero => rw [layers,Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [layers,pulled,ih,Nat.pow_succ,Nat.mul_comm (6^i) 6,Nat.mul_assoc]

theorem base_width (h i : Nat) (b : Pin) : (base h i b).width=5^h*6^i := by
  rw [base,atom_width,layer_size,List.length_cons,List.length_nil,Nat.mul_one]

theorem beacon_width (h i : Nat) : (beacon h i).width=5^h*6^(i+1) := by
  rw [beacon,atom_width,layer_size,show (lever 1).length=6 by rfl,Nat.pow_succ]

theorem Pair.nand_width (p q : Pair) (h i : Nat) :
    (p.nand q h i).width=2*p.width+4*q.width+5*(5^h*6^(i+1)) := by
  rw [nand,link_width,flip_width,thenAnd,bracket_width,bracket_width,base_width,
    beacon_width]
  omega

theorem Formula.width (e : Formula) (h i : Nat) (l : e.height≤i) :
    (e.code h i).width≤5^h*12^(i+1) := by
  induction e generalizing i with
  | leaf p =>
    rw [code,base_width]
    have s := Nat.pow_le_pow_left (show 6≤12 by decide) i
    apply Nat.mul_le_mul_left
    rw [Nat.pow_succ]
    omega
  | nand x y ix iy =>
    rw [height] at l
    cases i with
    | zero => omega
    | succ i =>
      rw [code,Pair.nand_width,Nat.add_sub_cancel,Nat.pow_succ _ (i+1),←Nat.mul_assoc (5^h) (12^(i+1)) 12]
      have g := Nat.mul_le_mul_left (5^h) (Nat.pow_le_pow_left (show 6≤12 by decide) (i+1))
      have f := ix i (by omega)
      have k := iy i (by omega)
      omega

theorem layout_width (e : Formula) (i : Nat) (l : e.height≤i) :
    (layout e i).length≤5*(60^(i+1)+1) := by
  have p := e.width (i+1) i l
  rw [←Nat.mul_pow,show 5*12=60 by decide,Pair.width] at p
  rw [layout,wire_length,canvas,List.length_append,List.length_cons,List.length_nil]
  omega

/-- A single positive projection of the variables and a single horizon
for all assignments. -/
theorem explicit (e : Formula) :
    ∃ s : List Pin, s.length≤5*(60^(e.height+1)+1) ∧
      ∀ a, third (sweepWord (s.map (value a)) (e.height+2))=some (e.eval a) :=
  ⟨layout e e.height,layout_width e _ (Nat.le_refl _),
    fun a => output e a (Nat.le_refl _)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
