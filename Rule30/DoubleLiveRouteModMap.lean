import Rule30.DoubleLiveRouteStripes

/-!
Finite control at a transfer. Every finished pair advances a
residue counter. At an even transfer an arbitrary table chooses
the new control state, which in turn selects one or an odd number
of credits per pair. At an odd transfer a second table decides halt.

The installer uses a fixed finite map for each pass. Its input is
the address reduced modulo twice the modulus, independently of
the unary operand. No initial or intermediate counter value is used.
-/
namespace Rule30.Two.Scale.Modular

structure Code where
  extra : Nat
  states : Nat
  period : Nat
  initial : Fin (states+1)
  fast : Fin (states+1) → Bool
  reload : Fin (states+1) → Fin (period+1) → Fin (states+1)
  accept : Fin (states+1) → Fin (period+1) → Bool

abbrev Key (a : Code) := Fin (a.states+1)
abbrev Phase (a : Code) := Fin (a.period+1)
abbrev Address (a : Code) := Fin (2*(a.period+1))
abbrev power (a : Code) := a.extra+1

def phase (a : Code) (d : Nat) : Phase a := ⟨d%(a.period+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def address (a : Code) (d : Nat) : Address a :=
  ⟨d%(2*(a.period+1)),Nat.mod_lt _ (by omega)⟩

theorem phase_next (a : Code) (d : Nat) :
    phase a ((phase a d).val+1)=phase a (d+1) :=
  Fin.ext (Nat.mod_add_mod d (a.period+1) 1)

theorem address_mul (a : Code) (x y : Nat) :
    address a ((address a x).val*(address a y).val)=address a (x*y) := by
  apply Fin.ext
  simp [address,Nat.mod_mul_mod,Nat.mul_mod_mod]

theorem address_phase (a : Code) (x : Nat) :
    phase a (address a x).val=phase a x := Fin.ext (Nat.mod_mul_left_mod x 2 _)

theorem address_half (a : Code) (x : Nat) :
    phase a ((address a x).val/2)=phase a (x/2) := by
  apply Fin.ext
  change x%(2*(a.period+1))/2%(a.period+1)=x/2%(a.period+1)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod]

/-- The entire change of map uses only bounded addresses, two
lookups and the finite instruction table. -/
def update (a : Code) (f : Address a → Address a × Key a) (i : Address a) :
    Address a × Key a :=
  let (w,q) := f (address a (2*i.val))
  (address a (w.val * rate (power a) (a.fast q)),
   a.reload q (phase a (address a (w.val*i.val)).val))

def atlas (a : Code) : Nat → Address a → Address a × Key a
  | 0 => fun _ => (address a 1,a.initial)
  | k+1 => update a (atlas a k)

def key (a : Code) (k d : Nat) := (atlas a k (address a d)).2
def quick (a : Code) (k d : Nat) := a.fast (key a k d)
def growth (a : Code) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => lift (growth a k (2*d)) (quick a k (2*d))

def mass (a : Code) (k d : Nat) := base (power a)^(growth a k d)*d

theorem limit (a : Code) (k d : Nat) : growth a k d≤k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (2*d)
    rw [growth,lift]
    split <;> omega

theorem dbl (a : Code) (d : Nat) :
    address a (2*(address a d).val)=address a (2*d) := Fin.ext (Nat.mul_mod_mod _ _ _)

theorem lift_eq (p u : Nat) (f : Bool) :
    base p^(lift u f)=base p^u*rate p f := by
  cases f <;> simp [lift,rate,Nat.pow_succ]

theorem factor (a : Code) (k d : Nat) :
    (atlas a k (address a d)).1=address a (base (power a)^(growth a k d)) := by
  induction k generalizing d with
  | zero => simp [atlas,growth]
  | succ k ih =>
    simp only [atlas,update,dbl,ih,growth,lift_eq,quick,key]
    exact Fin.ext (Nat.mod_mul_mod _ _ _)

theorem advance (a : Code) (k d : Nat) :
    key a (k+1) d=a.reload (key a k (2*d)) (phase a (mass a k (2*d)/2)) := by
  have h : mass a k (2*d)/2=base (power a)^(growth a k (2*d))*d := by
    rw [mass,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0<2)]
  simp only [key,atlas,update,dbl,factor,address_mul,address_phase,h]

def output (a : Code) (k : Nat) (i : Address a) : Phase a :=
  phase a ((address a ((atlas a k i).1.val*i.val)).val/2)

theorem output_eq (a : Code) (k d : Nat) :
    output a k (address a d)=phase a (mass a k d/2) := by
  rw [output,factor,address_mul,address_half,mass]

theorem parity (a : Code) (k d : Nat) : mass a k d%2=d%2 := by
  rw [mass,Nat.mul_mod,odd];omega

theorem mass_next (a : Code) (k d : Nat) :
    mass a (k+1) d=rate (power a) (quick a k (2*d))*(mass a k (2*d)/2) := by
  rw [mass,mass,growth,lift_eq,Nat.mul_left_comm (base (power a)^_) 2,
    Nat.mul_div_cancel_left _ (by decide : 0<2)]
  ac_rfl

end Rule30.Two.Scale.Modular
