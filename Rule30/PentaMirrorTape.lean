import Rule30.PentaMirrorDates

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

inductive Color where
  | go | wait | copy | prior
  deriving DecidableEq, Repr

def flash (k : Nat) := if k%2=0 then Color.copy else Color.prior
def block (k r : Nat) :=
  if r=0 then flash k else if r<length k then Color.wait else Color.go

def tape (D N v : Nat) :=
  if v<8 then Color.wait
  else if v<due D N 0 then Color.go
  else block (v/span D-N) (v%span D)

theorem decomposition (g : Good D N) (v : Nat) (l : due D N 0≤v) :
    ∃k r,v=due D N k+r ∧ r<span D := by
  have := large g
  have a : N≤v/span D := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm];exact l)
  refine ⟨v/span D-N,v%span D,?_,Nat.mod_lt _ (by omega)⟩
  rw [due,Nat.add_sub_cancel' a,Nat.div_add_mod]

theorem read (g : Good D N) (k : Nat) {r : Nat} (l : r<span D) :
    tape D N (due D N k+r)=block k r := by
  have e : due D N 0≤due D N k :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have := starts g
  rw [tape,if_neg (by omega),if_neg (by omega),due,
    Nat.mul_add_div (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt l]


theorem periodic (g : Good D N) {v : Nat} (l : due D N 0≤v) :
    tape D N (v+2*span D)=tape D N v := by
  obtain ⟨k,r,rfl,b⟩ := decomposition g v l
  rw [show due D N k+r+2*span D=due D N (k+1+1)+r by rw [next,next];omega,
    read g _ b,read g _ b]
  simp only [block,flash,length,show (k+1+1)%2=k%2 by omega]

theorem shared {M : Nat} (g : Good D N) (u : Good D M) (a : N%2=M%2)
    {v : Nat} (l : due D N 0≤v) (r : due D M 0≤v) :
    tape D N v=tape D M v := by
  have b := large g
  have f : N≤v/span D := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm];exact l)
  have h : M≤v/span D := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm];exact r)
  have := starts u
  simp only [tape,if_neg (show ¬v<8 by omega),if_neg (Nat.not_lt.mpr l),
    if_neg (Nat.not_lt.mpr r),block,flash,length,show (v/span D-N)%2=(v/span D-M)%2 by omega]


end Rule30.Penta.Mirror
