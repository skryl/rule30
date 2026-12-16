import Rule30.DoubleRelayBobbinScript

/-! Self-delimited most-significant-first counter digits. Zero needs no data bits. The initial program label has a separate unary field. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot
set_option Elab.async false

def value (x : Nat) : Tape → Nat
  | [] => x
  | b :: bs => value (2*x+b.toNat) bs

def digits (n : Nat) : Tape :=
  if n=0 then [] else digits (n/2) ++ [decide (n%2=1)]
termination_by n
decreasing_by omega

theorem value_snoc (x : Nat) (t : Tape) (b : Bool) :
    value x (t++[b])=2*value x t+b.toNat := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih => rw [List.cons_append,value,ih,value]

theorem decode (n : Nat) : value 0 (digits n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · subst n;rfl
    rw [value_snoc,ih (n/2) (by omega)]
    by_cases e : n%2=1 <;> simp [e] <;> omega

theorem width (n : Nat) : (digits n).length≤n.log2+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : 2≤n
    · have a := ih (n/2) (by omega)
      rw [digits,if_neg (by omega),List.length_append,List.length_singleton,
        Nat.log2,if_pos g]
      omega
    have : n=0 ∨ n=1 := by omega
    rcases this with rfl|rfl
    · rw [digits,if_pos rfl];simp
    rw [digits,if_neg (by decide),show 1/2=0 from rfl,digits,if_pos rfl];simp

def field (t : Tape) (rest : Tape) : Tape :=
  match t with
  | [] => false :: rest
  | b :: bs => true :: b :: field bs rest

def attach (x y k : Nat) (t : Tape) :=
  field (digits x) (field (digits y) (Script.field k t))

theorem field_length (w t : Tape) :
    (field w t).length=2*w.length+1+t.length := by
  induction w with
  | nil => rw [field,List.length_cons,List.length_nil];omega
  | cons b w ih => rw [field,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem attached (x y k : Nat) (t : Tape) :
    (attach x y k t).length=2*((digits x).length+(digits y).length)+k+3+t.length := by
  rw [attach,field_length,field_length,Script.field_length]
  omega

end Rule30.DoubleRelay.Bobbin.Script.Boot
