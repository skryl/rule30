import Rule30.QuickStopFreeFreshRow

/-! A small, explicitly checked list of seven-bit operands at each
phase saves most of the space needed to tabulate the upper bits.
Every honest path through the rows is included in the tables. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def index (b : Bool) (t z : Nat) := (menu b t).slot z-1

def Admitted (b : Bool) (t z : Nat) :=
  (menu b t).slot z=index b t z+1 ∧
  index b t z<(menu b t).count ∧
  (menu b t).get (index b t z)=z

instance (b : Bool) (t z : Nat) : Decidable (Admitted b t z) := by
  unfold Admitted
  infer_instance

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem initial : ∀ b : Bool, ∀ z : Fin 128,
    Map.Wave.cold z.val=true → z.val.testBit 5=b → Admitted b 0 z.val := by
  decide +kernel

private theorem carry : ∀ b : Bool, ∀ t : Fin 10, ∀ i : Fin (menu b t.val).count,
    ∀ h : Fin 2, Admitted b (t.val+1) (out t.val ((menu b t.val).get i.val) h.val) := by
  decide +kernel

variable {x : Row} {b : Bool} {n s t j w i : Nat}

theorem span_pos (b : Bool) : 0<span b := by cases b <;> decide

theorem route (g : ∀ r<11*s,run x r 20=(0x66f:Nat).testBit (r%11))
    (m : ∀ k≤s,Map.Wave.cold (operand (run x (11*k)))=true ∧ run x (11*k) 26=b)
    (l : t≤11*s) : Admitted b (t%11) (operand (run x t)) := by
  have base (r : Nat) (e : r≤11*s) (u : r%11=0) : Admitted b (r%11) (operand (run x r)) := by
    have v := m (r/11) (by omega)
    rw [show 11*(r/11)=r by omega] at v
    rw [u]
    exact initial b ⟨_,operand_lt _⟩ v.1 ((bit _ (i:=5) (by decide)).trans v.2)
  induction t with
  | zero => exact base _ l rfl
  | succ t ih =>
    by_cases a : (t+1)%11=0
    · exact base _ l a
    have u := (ih (by omega)).2
    have v := carry b ⟨t%11,by omega⟩ ⟨_,u.1⟩
      ⟨window (run x t) 28 (span b)%2,Nat.mod_lt _ (by decide)⟩
    dsimp only at v
    rw [u.2] at v
    rw [run,out_row (g _ (by omega)) (span_pos b),show (t+1)%11=t%11+1 by omega]
    exact v

theorem packed_bit {f : Nat → Nat} (a : i<j) (e : (f i).testBit w=true) :
    (packed n f j).testBit (2^n*i+w)=true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [packed,Nat.testBit_or]
    by_cases h : i=j
    · subst i
      simp [Nat.add_sub_cancel_left,e]
    simp [ih (by omega)]

theorem get_bit {y : Nat} (l : y<2^n) (e : w.testBit (2^n*i+y)=true) :
    (get n w (i+1)).testBit y=true := by
  simp [get,full,e,l]

def lane (b : Bool) (t : Nat) (x : Row) :=
  2^span b * index b t (operand x) + window x 28 (span b)

private theorem slice (h : Admitted b t (operand x)) (e : w.testBit (lane b t x)=true) :
    (get (span b) w ((menu b t).slot (operand x))).testBit (window x 28 (span b))=true := by
  rw [h.1]
  exact get_bit (window_lt _ _ _) e

theorem node_bit (a : Admitted b t (operand x))
    (h : Admitted b ((t+1)%11) (operand (step x)))
    (g : x 20=(0x66f:Nat).testBit t)
    (e : w.testBit (lane b ((t+1)%11) (step x))=true) :
    (packed (span b) (node b t w) (menu b t).count).testBit (lane b t x)=true := by
  apply packed_bit a.2.1
  have u := pre_row (slice h e)
  rw [out_row g (span_pos b)] at u
  unfold node
  rw [a.2.2,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and]
  rcases Nat.mod_two_eq_zero_or_one (window x 28 (span b)) with d|d <;> rw [d] at u
  · have v := even_bit (window_lt x 28 (span b)) (span_pos b)
      (Nat.mod_two_eq_zero_iff_testBit_zero.mp d)
    simp [show lowWidth-1=6 by decide,u,v]
  have v := odd_bit (window_lt x 28 (span b)) (span_pos b)
    (Nat.mod_two_eq_one_iff_testBit_zero.mp d)
  unfold odd at v
  simp [show lowWidth-1=6 by decide,u,v]

end Rule30.Quick.Stop.Free.Port.Fresh
