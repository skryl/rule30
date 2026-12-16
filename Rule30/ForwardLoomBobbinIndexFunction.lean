import Rule30.ForwardLoomBobbinIndexQuery

/-! A single Bobbin lookup yields any finite Boolean vector function. The data encoder only replicates the individual bits. Each output command is independent of both the argument and the truth table. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def value : Word → Nat
  | [] => 0
  | b::u => b.toNat+2*value u

def bits : Nat → Nat → Word
  | 0,_ => []
  | n+1,x => decide (x%2=1)::bits n (x/2)

def spread (r : Nat) : Word → Word
  | [] => []
  | b::u => List.replicate r b ++ spread (2*r) u

theorem inverse (u : Word) : bits u.length (value u)=u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons,bits,value]
    have v : (b.toNat+2*value u)/2=value u := by cases b <;> simp <;> omega
    rw [v,ih]
    cases b <;> simp <;> omega

theorem bound (u : Word) : value u<2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [List.length_cons,Nat.pow_succ,value]
    cases b <;> simp <;> omega

theorem copiesOf (u : Word) (r : Nat) :
    (spread r u).length+r=2^u.length*r ∧ (spread r u).count true=value u*r := by
  induction u generalizing r with
  | nil => simp [spread,value]
  | cons b u ih =>
    obtain ⟨h,g⟩ := ih (2*r)
    rw [spread,List.length_append,List.length_replicate,List.count_append,g,
      List.length_cons,Nat.pow_succ,Nat.mul_assoc,value,Nat.add_mul,
      Nat.mul_comm 2 (value u),Nat.mul_assoc]
    cases b <;> simp [List.count_replicate] <;> omega

def lut (n r : Nat) (F : Word → Nat → Bool) : Word :=
  (List.range (2^n*r)).map (fun k => F (bits n (k/r)) (k%r))

def compile (u : Word) (r m : Nat) (F : Word → Nat → Bool) :=
  input (spread r u) (lut u.length r F) m

def command (n r m j s : Nat) := query (2^n*r-r) (2^n*r) m j s

theorem entry (u : Word) (r j : Nat) (F : Word → Nat → Bool) (l : j<r) :
    let f := lut u.length r F
    let k := value u*r+j
    ∃ok : k<f.length,f[k]=F u j := by
  have h : value u*r+j<2^u.length*r := by
    have a := Nat.mul_le_mul_right r (bound u)
    rw [Nat.succ_mul] at a
    omega
  refine ⟨by simp [lut,h],?_⟩
  dsimp only [lut]
  rw [List.getElem_map,List.getElem_range]
  have d : (value u*r+j)/r=value u := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0<r),Nat.div_eq_of_lt l,Nat.zero_add]
  rw [d,inverse,Nat.add_comm _ j,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]

theorem computes (u : Word) (r m j s : Nat) (F : Word → Nat → Bool) (l : j<r) (stage : s<3) :
    codes (compile u r m F) (command u.length r m j s) s (F u j) := by
  obtain ⟨ok,e⟩ := entry u r j F l
  obtain ⟨h,g⟩ := copiesOf u r
  have p := get (spread r u) (lut u.length r F) m j s stage (by rw [g]; exact ok)
  have w : (spread r u).length=2^u.length*r-r := by omega
  have y : (lut u.length r F).length=2^u.length*r := by simp [lut]
  simp only [w,g,y,e] at p
  exact p

end Rule30.ForwardLoom.Bobbin.Fifo.Index
